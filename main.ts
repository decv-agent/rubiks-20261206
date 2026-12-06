// Rubik's Cube solver: two-phase (Kociemba) search implemented from scratch
// in cubie form. Phase 1 drives twist/flip/slice coordinates into the
// subgroup H; phase 2 solves inside H with corner, UD-edge and slice-edge
// permutation coordinates. Pruning tables are joint-coordinate BFS tables
// built at startup. The search is iterative-deepening DFS bounded by fixed
// node budgets (never the wall clock), run over six orientations (three
// axes, each on the cube and its inverse), with improvement rounds that
// spend the budget where the current best solution is longest. Two runs
// therefore produce byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- cubie model ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const FACE_IDX = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };
// The six quarter turns (U R F D L B) as cubie permutations.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function mulC(c, m) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { const f = m.cp[i]; cp[i] = c.cp[f]; co[i] = (c.co[f] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = m.ep[i]; ep[i] = c.ep[f]; eo[i] = (c.eo[f] + m.eo[i]) & 1; }
  return { cp, co, ep, eo };
}
const ID = { cp: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7]), co: new Int8Array(8), ep: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), eo: new Int8Array(12) };
// 18 moves: face*3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let c = ID;
  for (let p = 0; p < 3; p++) { c = mulC(c, BASIC[f]); MOVES.push(c); }
}
function parseFacelets(s) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  const cmap = {}, emap = {};
  CCOL.forEach((c, i) => { cmap[[...c].sort().join('')] = i; });
  ECOL.forEach((c, i) => { emap[[...c].sort().join('')] = i; });
  for (let i = 0; i < 8; i++) {
    const cols = CF[i].map((j) => s[j]);
    cp[i] = cmap[[...cols].sort().join('')];
    co[i] = cols.findIndex((ch) => ch === 'U' || ch === 'D');
  }
  for (let i = 0; i < 12; i++) {
    const cols = EF[i].map((j) => s[j]);
    ep[i] = emap[[...cols].sort().join('')];
    const home = ECOL[ep[i]];
    eo[i] = cols[0] === home[0] ? 0 : 1;
    // orientation convention: eo=0 when the U/D colour (or F/B for slice edges) sits on the first facelet
    if (ep[i] >= 8) eo[i] = (cols[0] === 'F' || cols[0] === 'B') ? 0 : 1;
    else eo[i] = (cols[0] === 'U' || cols[0] === 'D') ? 0 : 1;
  }
  return { cp, co, ep, eo };
}
function inverseCube(c) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

// ---------- coordinates ----------
function twistCoord(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function flipCoord(eo) { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + eo[i]; return t; }
const Cnk = [];
for (let n = 0; n <= 12; n++) { Cnk[n] = [1]; for (let k = 1; k <= n; k++) Cnk[n][k] = (Cnk[n - 1][k - 1] || 0) + (Cnk[n - 1][k] || 0); }
function cnk(n, k) { return k < 0 || k > n ? 0 : Cnk[n][k]; }
function sliceCoord(ep) {
  // rank of the 4 positions holding slice edges (8..11); solved = 494
  let r = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { r += cnk(i, k + 1); k++; }
  return r;
}
const SLICE_GOAL = 494;
function permRank(p, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; r = r * (n - i) + c; }
  return r;
}
function permUnrank(r, n, base) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(base + i);
  const p = new Int8Array(n);
  for (let i = 0; i < n; i++) { let f = 1; for (let j = 2; j <= n - 1 - i; j++) f *= j; const idx = (r / f) | 0; r -= idx * f; p[i] = avail.splice(idx, 1)[0]; }
  return p;
}
function cornerCoord(cp) { return permRank(cp, 8); }
function udEdgeCoord(ep) { return permRank(ep.subarray(0, 8), 8); }
function slicePermCoord(ep) { const p = [ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]; return permRank(p, 4); }

// move tables for coordinates, built from representative cubies
function buildMoveTable(size, rep, coord) {
  const t = new Int32Array(size * 18);
  for (let c = 0; c < size; c++) {
    const cubie = rep(c);
    for (let m = 0; m < 18; m++) t[c * 18 + m] = coord(mulC(cubie, MOVES[m]));
  }
  return t;
}
function repTwist(t) {
  const co = new Int8Array(8); let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return { cp: ID.cp, co, ep: ID.ep, eo: ID.eo };
}
function repFlip(f) {
  const eo = new Int8Array(12); let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f & 1; s += eo[i]; f >>= 1; }
  eo[11] = s & 1;
  return { cp: ID.cp, co: ID.co, ep: ID.ep, eo };
}
function repSlice(r) {
  // unrank combination: positions p0<p1<p2<p3 with sum C(pi, i+1) = r
  const pos = [0, 0, 0, 0];
  for (let k = 3; k >= 0; k--) { let p = k; while (cnk(p + 1, k + 1) <= r) p++; pos[k] = p; r -= cnk(p, k + 1); }
  const ep = new Int8Array(12); let si = 8, ui = 0;
  for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? si++ : ui++;
  return { cp: ID.cp, co: ID.co, ep, eo: ID.eo };
}
function repCorner(c) { return { cp: permUnrank(c, 8, 0), co: ID.co, ep: ID.ep, eo: ID.eo }; }
function repUDEdge(c) { const p = permUnrank(c, 8, 0); const ep = new Int8Array(12); ep.set(p); ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11; return { cp: ID.cp, co: ID.co, ep, eo: ID.eo }; }
function repSlicePerm(c) { const p = permUnrank(c, 4, 8); const ep = Int8Array.from(ID.ep); ep[8] = p[0]; ep[9] = p[1]; ep[10] = p[2]; ep[11] = p[3]; return { cp: ID.cp, co: ID.co, ep, eo: ID.eo }; }

const twistMove = buildMoveTable(2187, repTwist, (c) => twistCoord(c.co));
const flipMove = buildMoveTable(2048, repFlip, (c) => flipCoord(c.eo));
const sliceMove = buildMoveTable(495, repSlice, (c) => sliceCoord(c.ep));
const cornerMove = buildMoveTable(40320, repCorner, (c) => cornerCoord(c.cp));
const udEdgeMove = buildMoveTable(40320, repUDEdge, (c) => udEdgeCoord(c.ep));
const slicePermMove = buildMoveTable(24, repSlicePerm, (c) => slicePermCoord(c.ep));

// ---------- pruning tables (joint BFS) ----------
function bfs2(sizeA, moveA, sizeB, moveB, goalA, goalB, moves) {
  const dist = new Int8Array(sizeA * sizeB).fill(-1);
  const q = new Int32Array(sizeA * sizeB);
  let qh = 0, qt = 0;
  const start = goalA * sizeB + goalB;
  dist[start] = 0; q[qt++] = start;
  while (qh < qt) {
    const cur = q[qh++]; const a = (cur / sizeB) | 0, b = cur - a * sizeB; const d = dist[cur] + 1;
    for (const m of moves) {
      const na = moveA[a * 18 + m], nb = moveB[b * 18 + m];
      const ni = na * sizeB + nb;
      if (dist[ni] < 0) { dist[ni] = d; q[qt++] = ni; }
    }
  }
  return dist;
}
const ALL_MOVES = [...Array(18).keys()];
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const pTwistSlice = bfs2(2187, twistMove, 495, sliceMove, 0, SLICE_GOAL, ALL_MOVES);
const pFlipSlice = bfs2(2048, flipMove, 495, sliceMove, 0, SLICE_GOAL, ALL_MOVES);
const pCornerSP = bfs2(40320, cornerMove, 24, slicePermMove, 0, 0, P2_MOVES);
const pEdgeSP = bfs2(40320, udEdgeMove, 24, slicePermMove, 0, 0, P2_MOVES);

// ---------- search ----------
let nodes = 0, nodeBudget = 0;
const p1Moves = new Int8Array(24), p2Moves = new Int8Array(24);
let bestTotal = 99, bestMoves = null;

function phase2Search(corner, udEdge, sp, depth, maxDepth, prevFace, prevAxis2) {
  if (nodes >= nodeBudget) return -1;
  nodes++;
  if (corner === 0 && udEdge === 0 && sp === 0) return depth;
  if (depth === maxDepth) return -1;
  const h = Math.max(pCornerSP[corner * 24 + sp], pEdgeSP[udEdge * 24 + sp]);
  if (depth + h > maxDepth) return -1;
  for (const m of P2_MOVES) {
    const face = (m / 3) | 0, axis = face % 3;
    if (face === prevFace) continue;
    if (axis === (prevFace % 3) && prevFace >= 0) { if (face < prevFace) continue; if (prevAxis2) continue; }
    p2Moves[depth] = m;
    const found = phase2Search(cornerMove[corner * 18 + m], udEdgeMove[udEdge * 18 + m], slicePermMove[sp * 18 + m], depth + 1, maxDepth, face, axis === (prevFace % 3) && prevFace >= 0);
    if (found >= 0) return found;
    if (nodes >= nodeBudget) return -1;
  }
  return -1;
}

function tryPhase2(cubie, p1Len) {
  const corner = cornerCoord(cubie.cp), udEdge = udEdgeCoord(cubie.ep), sp = slicePermCoord(cubie.ep);
  const lb = Math.max(pCornerSP[corner * 24 + sp], pEdgeSP[udEdge * 24 + sp]);
  const maxD = bestTotal - 1 - p1Len;
  for (let d = lb; d <= maxD; d++) {
    const found = phase2Search(corner, udEdge, sp, 0, d, -1, false);
    if (found >= 0) {
      bestTotal = p1Len + found;
      bestMoves = [...p1Moves.subarray(0, p1Len), ...p2Moves.subarray(0, found)];
      return;
    }
    if (nodes >= nodeBudget) return;
  }
}

function phase1Search(cubie0, twist, flip, slice, depth, maxDepth, prevFace, prevAxis2) {
  if (nodes >= nodeBudget) return;
  nodes++;
  if (depth === maxDepth) {
    if (twist === 0 && flip === 0 && slice === SLICE_GOAL) {
      let cubie = cubie0;
      for (let i = 0; i < maxDepth; i++) cubie = mulC(cubie, MOVES[p1Moves[i]]);
      tryPhase2(cubie, maxDepth);
    }
    return;
  }
  const h = Math.max(pTwistSlice[twist * 495 + slice], pFlipSlice[flip * 495 + slice]);
  if (depth + h > maxDepth) return;
  // also prune against best total: even a perfect phase2 (>= its lb at H) is unknown here;
  // use maxDepth < bestTotal as the outer bound instead.
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0, axis = face % 3;
    if (face === prevFace) continue;
    if (prevFace >= 0 && axis === prevFace % 3) { if (face < prevFace) continue; if (prevAxis2) continue; }
    p1Moves[depth] = m;
    phase1Search(cubie0, twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], depth + 1, maxDepth, face, prevFace >= 0 && axis === prevFace % 3);
    if (nodes >= nodeBudget) return;
  }
}

function solveOrientation(cubie, budget) {
  nodes = 0; nodeBudget = budget;
  bestTotal = 99; bestMoves = null;
  const twist = twistCoord(cubie.co), flip = flipCoord(cubie.eo), slice = sliceCoord(cubie.ep);
  const lb = Math.max(pTwistSlice[twist * 495 + slice], pFlipSlice[flip * 495 + slice]);
  for (let d1 = lb; d1 < bestTotal && nodes < nodeBudget; d1++) {
    phase1Search(cubie, twist, flip, slice, 0, d1, -1, false);
  }
  return bestMoves;
}

// ---------- orientations: 3 axes x {cube, inverse} ----------
// Facelet 3D positions/normals, faces U R F D L B (index 9*face + r*3 + c).
const FL_POS = [], FL_NOR = [];
const NOR = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
for (let face = 0; face < 6; face++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  let p;
  if (face === 0) p = [c - 1, 1, r - 1];
  else if (face === 1) p = [1, 1 - r, 1 - c];
  else if (face === 2) p = [c - 1, 1 - r, 1];
  else if (face === 3) p = [c - 1, -1, 1 - r];
  else if (face === 4) p = [-1, 1 - r, c - 1];
  else p = [1 - c, 1 - r, -1];
  FL_POS.push(p); FL_NOR.push(NOR[face]);
}
const FL_INDEX = new Map();
FL_POS.forEach((p, i) => FL_INDEX.set(p.join(',') + '|' + FL_NOR[i].join(','), i));
function rotationPerm(rot) {
  // returns perm where newFacelets[i] = oldFacelets[perm[i]] after rotating the cube by rot
  const perm = new Int8Array(54);
  for (let i = 0; i < 54; i++) {
    const p = FL_POS[i], n = FL_NOR[i];
    // inverse rotation: apply rot three times
    let q = p, m = n;
    for (let k = 0; k < 3; k++) { q = rot(q); m = rot(m); }
    perm[i] = FL_INDEX.get(q.join(',') + '|' + m.join(','));
  }
  return perm;
}
const ROT_X = (v) => [v[0], v[2], -v[1]]; // F -> U
const ROT_Z = (v) => [-v[1], v[0], v[2]]; // R -> U
const AXES = [
  { perm: null, faceMap: [0, 1, 2, 3, 4, 5], letterMap: null },
  // ROT_X sends F->U, U->B, B->D, D->F; letters follow their centres.
  { perm: rotationPerm(ROT_X), faceMap: [2, 1, 3, 5, 4, 0], letterMap: { U: 'B', R: 'R', F: 'U', D: 'F', L: 'L', B: 'D' } },
  // ROT_Z sends R->U, U->L, L->D, D->R.
  { perm: rotationPerm(ROT_Z), faceMap: [1, 3, 2, 4, 0, 5], letterMap: { U: 'L', R: 'U', F: 'F', D: 'R', L: 'D', B: 'B' } },
];
function rotateFacelets(s, ax) {
  if (!ax.perm) return s;
  let out = '';
  for (let i = 0; i < 54; i++) out += ax.letterMap[s[ax.perm[i]]];
  return out;
}
function mapMovesBack(moves, faceMap, inverted) {
  let ms = moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
  if (inverted) ms = ms.reverse().map((m) => ((m / 3) | 0) * 3 + (2 - (m % 3)));
  return ms;
}

function solveCube(facelets, budgetPerOrientation) {
  let best = null;
  for (const ax of AXES) {
    const rotated = rotateFacelets(facelets, ax);
    const cubie = parseFacelets(rotated);
    for (const inverted of [false, true]) {
      const c = inverted ? inverseCube(cubie) : cubie;
      const sol = solveOrientation(c, budgetPerOrientation);
      if (sol) {
        const mapped = mapMovesBack(sol, ax.faceMap, inverted);
        if (!best || mapped.length < best.length) best = mapped;
      }
    }
  }
  return best;
}

// ---------- main ----------
const ids = readdirSync(I).sort();
const cubes = ids.map((id) => readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
// Pass 1: moderate budget everywhere so every cube has a solution.
let BUDGET1 = 300000;
const sols = cubes.map((s) => solveCube(s, BUDGET1));
// Pass 2: spend more on the longest solutions (deterministic order).
const order = sols.map((s, i) => [s ? s.length : 99, i]).sort((a, b) => b[0] - a[0]);
for (const [len, i] of order) {
  if (len <= 17) continue;
  const better = solveCube(cubes[i], 5000000);
  if (better && (!sols[i] || better.length < sols[i].length)) sols[i] = better;
}
const NAMES = ['U', 'R', 'F', 'D', 'L', 'B'];
ids.forEach((id, i) => {
  mkdirSync(join(O, id), { recursive: true });
  const text = sols[i].map((m) => NAMES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
  writeFileSync(join(O, id, 'solution.txt'), text + '\n');
});
