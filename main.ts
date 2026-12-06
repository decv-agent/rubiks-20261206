// Rubik's Cube solver: two-phase (Kociemba) search implemented from scratch
// in cubie form. Phase 1 drives twist/flip/slice coordinates into the
// subgroup H; phase 2 solves inside H with corner, UD-edge and slice-edge
// permutation coordinates. Pruning uses joint-coordinate BFS tables
// (twist/slice, flip/slice, twist/flip, corner/slice-perm, edge/slice-perm)
// plus a bidirectional phase-2 table: exact phase-2 distances for every
// state within 8 moves of solved, so phase-2 IDA* only searches the
// remaining gap. Both DFS levels order children by heuristic value using
// typed-array scratch (no per-node allocation), phase 1 maintains the
// cubie incrementally with apply/undo, and phase 2 memoises exact
// distances and proven lower bounds across H states. The search runs over
// six orientations (three axes, cube and inverse) in resumable rounds
// bounded by fixed node budgets (never the wall clock), spending more
// rounds on the cubes with the longest current solutions. Two runs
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
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let c = ID;
  for (let p = 0; p < 3; p++) { c = mulC(c, BASIC[f]); MOVES.push(c); }
}
// flat move arrays: move m = face*3 + power (0 quarter, 1 half, 2 counter)
const mCp = new Int8Array(18 * 8), mCo = new Int8Array(18 * 8), mEp = new Int8Array(18 * 12), mEo = new Int8Array(18 * 12);
for (let m = 0; m < 18; m++) {
  mCp.set(MOVES[m].cp, m * 8); mCo.set(MOVES[m].co, m * 8);
  mEp.set(MOVES[m].ep, m * 12); mEo.set(MOVES[m].eo, m * 12);
}
const invMove = (m) => ((m / 3) | 0) * 3 + (2 - (m % 3));
const faceOf = new Int8Array(18), axisOf = new Int8Array(18);
const moveLists = [];
for (let pf = -1; pf < 6; pf++) for (let a2 = 0; a2 < 2; a2++) {
  const list = [];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0, axis = face % 3;
    if (face === pf) continue;
    if (pf >= 0 && axis === pf % 3) { if (face < pf) continue; if (a2) continue; }
    list.push(m);
  }
  moveLists.push(Int8Array.from(list));
}
for (let m = 0; m < 18; m++) { faceOf[m] = (m / 3) | 0; axisOf[m] = faceOf[m] % 3; }
const quarters = (m) => (m % 3) + 1;
const cancels = (a, b) => ((quarters(a) + quarters(b)) & 3) === 0;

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
  let r = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { r += cnk(i, k + 1); k++; }
  return r;
}
const SLICE_GOAL = 494;
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POP8 = new Int8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function rank8(p) {
  let r = 0, mask = 0;
  for (let i = 0; i < 8; i++) { const v = p[i]; r = r * (8 - i) + v - POP8[mask & ((1 << v) - 1)]; mask |= 1 << v; }
  return r;
}
function rank4(a, b, c, d) {
  let r = 0;
  r = r * 4 + ((b < a) + (c < a) + (d < a));
  r = r * 3 + ((c < b) + (d < b));
  r = r * 2 + (d < c);
  return r;
}
function unrank8(r, out) {
  let mask = 0xFF;
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i]; let idx = (r / f) | 0; r -= idx * f;
    let v = 0;
    for (;;) { if (mask & (1 << v)) { if (idx === 0) break; idx--; } v++; }
    out[i] = v; mask &= ~(1 << v);
  }
}
function unrank4(r, out) {
  const avail = [0, 1, 2, 3];
  for (let i = 0; i < 4; i++) { const f = FACT[3 - i]; const idx = (r / f) | 0; r -= idx * f; out[i] = avail[idx]; avail.splice(idx, 1); }
}
function cornerCoord(cp) { return rank8(cp); }
function udEdgeCoord(ep) { return rank8(ep); } // ep[0..7] must be a perm of 0..7 (H states)
function slicePermCoord(ep) { return rank4(ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8); }

const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const ALL_MOVES = [...Array(18).keys()];

// ---------- move tables (built directly, no cubie allocation) ----------
const twistMove = new Int32Array(2187 * 18);
{
  const co = new Int8Array(8);
  for (let t = 0; t < 2187; t++) {
    let x = t, s = 0;
    for (let i = 6; i >= 0; i--) { co[i] = x % 3; s += co[i]; x = (x / 3) | 0; }
    co[7] = (3 - (s % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      let nt = 0; const b = m * 8;
      for (let i = 0; i < 7; i++) nt = nt * 3 + ((co[mCp[b + i]] + mCo[b + i]) % 3);
      twistMove[t * 18 + m] = nt;
    }
  }
}
const flipMove = new Int32Array(2048 * 18);
{
  const eo = new Int8Array(12);
  for (let f = 0; f < 2048; f++) {
    let x = f, s = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = x & 1; s += eo[i]; x >>= 1; }
    eo[11] = s & 1;
    for (let m = 0; m < 18; m++) {
      let nf = 0; const b = m * 12;
      for (let i = 0; i < 11; i++) nf = nf * 2 + (eo[mEp[b + i]] ^ mEo[b + i]);
      flipMove[f * 18 + m] = nf;
    }
  }
}
const sliceMove = new Int32Array(495 * 18);
{
  const ep = new Int8Array(12), pos = [0, 0, 0, 0];
  for (let r0 = 0; r0 < 495; r0++) {
    let r = r0;
    for (let k = 3; k >= 0; k--) { let p = k; while (cnk(p + 1, k + 1) <= r) p++; pos[k] = p; r -= cnk(p, k + 1); }
    let si = 8, ui = 0;
    for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? si++ : ui++;
    for (let m = 0; m < 18; m++) {
      let nr = 0, k = 0; const b = m * 12;
      for (let i = 0; i < 12; i++) if (ep[mEp[b + i]] >= 8) { nr += cnk(i, k + 1); k++; }
      sliceMove[r0 * 18 + m] = nr;
    }
  }
}
const cornerMove = new Int32Array(40320 * 18);
{
  const cp = new Int8Array(8), nc = new Int8Array(8);
  for (let c = 0; c < 40320; c++) {
    unrank8(c, cp);
    for (let m = 0; m < 18; m++) {
      const b = m * 8;
      for (let i = 0; i < 8; i++) nc[i] = cp[mCp[b + i]];
      cornerMove[c * 18 + m] = rank8(nc);
    }
  }
}
const udEdgeMove = new Int32Array(40320 * 18);
{
  const ep = new Int8Array(12), nu = new Int8Array(8);
  ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
  for (let c = 0; c < 40320; c++) {
    unrank8(c, nu); ep.set(nu);
    for (const m of P2_MOVES) {
      const b = m * 12;
      for (let i = 0; i < 8; i++) nu[i] = ep[mEp[b + i]];
      udEdgeMove[c * 18 + m] = rank8(nu);
    }
  }
}
const slicePermMove = new Int32Array(24 * 18);
{
  const ep = new Int8Array(12), sp = new Int8Array(4);
  for (let i = 0; i < 8; i++) ep[i] = i;
  for (let c = 0; c < 24; c++) {
    unrank4(c, sp);
    ep[8] = sp[0] + 8; ep[9] = sp[1] + 8; ep[10] = sp[2] + 8; ep[11] = sp[3] + 8;
    for (const m of P2_MOVES) {
      const b = m * 12;
      slicePermMove[c * 18 + m] = rank4(ep[mEp[b + 8]] - 8, ep[mEp[b + 9]] - 8, ep[mEp[b + 10]] - 8, ep[mEp[b + 11]] - 8);
    }
  }
}

// ---------- pruning tables (joint BFS) ----------
function bfs2(sizeA, moveA, sizeB, moveB, goalA, goalB, moves) {
  const dist = new Int8Array(sizeA * sizeB).fill(-1);
  const q = new Int32Array(sizeA * sizeB);
  let qh = 0, qt = 0;
  const start = goalA * sizeB + goalB;
  dist[start] = 0; q[qt++] = start;
  const nm = moves.length;
  while (qh < qt) {
    const cur = q[qh++]; const a = (cur / sizeB) | 0, b = cur - a * sizeB; const d = dist[cur] + 1;
    const ab = a * 18, bb = b * 18;
    for (let i = 0; i < nm; i++) {
      const m = moves[i];
      const ni = moveA[ab + m] * sizeB + moveB[bb + m];
      if (dist[ni] < 0) { dist[ni] = d; q[qt++] = ni; }
    }
  }
  return dist;
}
function bfs1(size, move, goal, moves) {
  const dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  dist[goal] = 0; q[qt++] = goal;
  while (qh < qt) {
    const cur = q[qh++]; const d = dist[cur] + 1; const b = cur * 18;
    for (const m of moves) { const ni = move[b + m]; if (dist[ni] < 0) { dist[ni] = d; q[qt++] = ni; } }
  }
  return dist;
}
const pTwistSlice = bfs2(2187, twistMove, 495, sliceMove, 0, SLICE_GOAL, ALL_MOVES);
const pFlipSlice = bfs2(2048, flipMove, 495, sliceMove, 0, SLICE_GOAL, ALL_MOVES);
const pTwistFlip = bfs2(2187, twistMove, 2048, flipMove, 0, 0, ALL_MOVES);
const pCornerSP = bfs2(40320, cornerMove, 24, slicePermMove, 0, 0, P2_MOVES);
const pEdgeSP = bfs2(40320, udEdgeMove, 24, slicePermMove, 0, 0, P2_MOVES);
const cornerDist = bfs1(40320, cornerMove, 0, ALL_MOVES);

// ---------- bidirectional phase-2 table: exact distances within 8 of solved ----------
const P2BFS_DEPTH = 8;
const HSIZE = 1 << 23, HMASK = HSIZE - 1, HEMPTY = 0xFFFFFFFF;
const hPack = new Uint32Array(HSIZE).fill(HEMPTY);
const hSp = new Int8Array(HSIZE), hDist = new Int8Array(HSIZE), hMove = new Int8Array(HSIZE);
function hIndex(pack, sp) {
  let x = Math.imul(pack ^ Math.imul(sp + 1, 0x9E3779B1), 2654435761);
  return (x >>> 0) & HMASK;
}
function hLookup(corner, ud, sp) {
  const pack = corner * 65536 + ud;
  let idx = hIndex(pack, sp);
  for (;;) {
    const p = hPack[idx];
    if (p === HEMPTY) return -1;
    if (p === pack && hSp[idx] === sp) return idx;
    idx = (idx + 1) & HMASK;
  }
}
function hInsert(pack, sp, dist, move) {
  let idx = hIndex(pack, sp);
  for (;;) {
    const p = hPack[idx];
    if (p === HEMPTY) { hPack[idx] = pack; hSp[idx] = sp; hDist[idx] = dist; hMove[idx] = move; return true; }
    if (p === pack && hSp[idx] === sp) return false;
    idx = (idx + 1) & HMASK;
  }
}
{
  const qPack = new Uint32Array(5500000), qSp = new Uint8Array(5500000), qDist = new Uint8Array(5500000);
  let qh = 0, qt = 0;
  hInsert(0, 0, 0, 0); qPack[qt] = 0; qSp[qt] = 0; qDist[qt] = 0; qt++;
  while (qh < qt) {
    const pack = qPack[qh], sp = qSp[qh], d = qDist[qh]; qh++;
    if (d === P2BFS_DEPTH) continue;
    const corner = pack >>> 16, ud = pack & 0xFFFF;
    const cb = corner * 18, ub = ud * 18, sb = sp * 18;
    for (const m of P2_MOVES) {
      const nc = cornerMove[cb + m], nu = udEdgeMove[ub + m], ns = slicePermMove[sb + m];
      const npack = nc * 65536 + nu;
      if (hInsert(npack, ns, d + 1, invMove(m))) {
        qPack[qt] = npack; qSp[qt] = ns; qDist[qt] = d + 1; qt++;
      }
    }
  }
}

// ---------- coset BFS table: exact phase-1 distances within 8 of H ----------
const COSET_DEPTH = 7;
const CSIZE = 1 << 25, CMASK = CSIZE - 1, CEMPTY = 0xFFFFFFFF;
const cKey = new Uint32Array(CSIZE).fill(CEMPTY);
const cDist = new Int8Array(CSIZE);
function cIndex(key) {
  let x = Math.imul(key ^ (key >>> 16), 2654435761);
  return (x >>> 0) & CMASK;
}
function cLookup(twist, flip, slice) {
  const key = (twist * 2048 + flip) * 495 + slice;
  let idx = cIndex(key);
  for (;;) {
    const k = cKey[idx];
    if (k === CEMPTY) return -1;
    if (k === key) return cDist[idx];
    idx = (idx + 1) & CMASK;
  }
}
{
  const qKey = new Uint32Array(14000000), qDist = new Uint8Array(14000000);
  let qh = 0, qt = 0;
  const startKey = 494;
  let idx = cIndex(startKey); cKey[idx] = startKey; cDist[idx] = 0;
  qKey[qt] = startKey; qDist[qt] = 0; qt++;
  const CMOVES = ALL_MOVES;
  while (qh < qt) {
    const key = qKey[qh], d = qDist[qh]; qh++;
    if (d === COSET_DEPTH) continue;
    const slice = key % 495, tf = (key / 495) | 0, flip = tf % 2048, twist = (tf / 2048) | 0;
    const tb = twist * 18, fb = flip * 18, sb = slice * 18;
    for (const m of CMOVES) {
      const nk = (twistMove[tb + m] * 2048 + flipMove[fb + m]) * 495 + sliceMove[sb + m];
      let ix = cIndex(nk);
      for (;;) {
        const k = cKey[ix];
        if (k === CEMPTY) { cKey[ix] = nk; cDist[ix] = d + 1; qKey[qt] = nk; qDist[qt] = d + 1; qt++; break; }
        if (k === nk) break;
        ix = (ix + 1) & CMASK;
      }
    }
  }
}

// ---------- search state ----------
let nodes = 0, nodeBudget = 0;
let curCube = null, curOrient = null, curCorner = 0;
const p1Moves = new Int8Array(64), p2Moves = new Int8Array(32);
let foundLen = 0, foundEff = 0;
// incremental cubie for phase 1
// The edge permutation is reconstructed at H leaves from the phase-1 move
// path (leaves are ~2% of phase-1 nodes, so this beats apply/undo per node).
const curEp = new Int8Array(12), tmpEp = new Int8Array(12);
function reconstructEp(p1Len) {
  curEp.set(curOrient.cubie.ep);
  for (let i = 0; i < p1Len; i++) {
    const be = p1Moves[i] * 12;
    tmpEp.set(curEp);
    for (let j = 0; j < 12; j++) curEp[j] = tmpEp[mEp[be + j]];
  }
}
// phase-2 memoisation: exact effective distances and proven lower bounds
const memo = new Map(); // key -> {lb, d, moves}
function mergeMoves(list) {
  const stack = [];
  for (const m of list) {
    const face = (m / 3) | 0;
    if (stack.length && ((stack[stack.length - 1] / 3) | 0) === face) {
      const top = stack.pop();
      const q = (quarters(top) + quarters(m)) & 3;
      if (q !== 0) stack.push(face * 3 + (q - 1));
    } else stack.push(m);
  }
  return stack;
}

// ---------- phase 2 ----------
const cand2Move = new Int8Array(32 * 10), cand2Corner = new Int32Array(32 * 10), cand2Ud = new Int32Array(32 * 10), cand2Sp = new Int8Array(32 * 10);
const cand2Key = new Int32Array(32 * 10), cand2Cost = new Int8Array(32 * 10), cand2Axis2 = new Int8Array(32 * 10), cand2Idx = new Int8Array(32 * 10);
let p1LastMove = -1, p1LastAxis2 = false;

function phase2DFS(corner, ud, sp, moveIdx, depthEff, bound, prevFace, prevAxis2, isRoot) {
  if (nodes >= nodeBudget) return -1;
  nodes++;
  if (corner === 0 && ud === 0 && sp === 0) { foundLen = moveIdx; foundEff = depthEff; return 1; }
  const stateKey = (corner * 40320 + ud) * 24 + sp;
  const ctx = isRoot ? 64 + (p1LastMove + 1) * 2 + (p1LastAxis2 ? 1 : 0) : (prevFace + 1) * 2 + (prevAxis2 ? 1 : 0);
  const key = stateKey * 128 + ctx;
  const useMemo = moveIdx <= 3;
  const me = useMemo ? memo.get(key) : undefined;
  const lbMemo = me ? me.lb : undefined;
  if (me && me.d !== undefined) {
    if (depthEff + me.d <= bound) {
      p2Moves.set(me.moves, moveIdx);
      foundLen = moveIdx + me.moves.length; foundEff = depthEff + me.d;
      return 1;
    }
    return 0;
  }
  if (lbMemo !== undefined && depthEff + lbMemo > bound) return 0;
  const hIdx = hLookup(corner, ud, sp);
  if (hIdx >= 0) {
    const distB = hDist[hIdx], firstMove = hMove[hIdx];
    let discount = 0;
    if (moveIdx === 0) {
      if (p1LastMove >= 0 && ((firstMove / 3) | 0) === ((p1LastMove / 3) | 0) && !cancels(p1LastMove, firstMove)) discount = 1;
    } else {
      const prevMove = p2Moves[moveIdx - 1];
      if (((firstMove / 3) | 0) === ((prevMove / 3) | 0)) discount = cancels(prevMove, firstMove) ? 2 : 1;
    }
    const dEff = distB - discount;
    if (depthEff + dEff <= bound) {
      let c = corner, u = ud, s = sp, len = 0;
      while (!(c === 0 && u === 0 && s === 0)) {
        const ix = hLookup(c, u, s); const mv = hMove[ix];
        p2Moves[moveIdx + len] = mv; len++;
        c = cornerMove[c * 18 + mv]; u = udEdgeMove[u * 18 + mv]; s = slicePermMove[s * 18 + mv];
      }
      foundLen = moveIdx + len; foundEff = depthEff + dEff;
      if (!isRoot || discount > 0 || (lbMemo !== undefined && lbMemo >= dEff)) {
        if (useMemo) memo.set(key, { lb: dEff, d: dEff, moves: Int8Array.from(p2Moves.subarray(moveIdx, foundLen)) });
      }
      return 1;
    }
    if (!isRoot || discount > 0 || distB === 0) {
      if (useMemo && (lbMemo === undefined || dEff > lbMemo)) memo.set(key, { lb: dEff });
      return 0;
    }
    // root, discount 0, distB > bound: a merge child may still reach bound; explore below
  } else {
    let h = Math.max(pCornerSP[corner * 24 + sp], pEdgeSP[ud * 24 + sp], P2BFS_DEPTH + 1);
    if (isRoot) h = Math.max(0, h - 1);
    if (depthEff + h > bound) {
      if (useMemo && (lbMemo === undefined || h > lbMemo)) memo.set(key, { lb: h });
      return 0;
    }
  }
  // generate ordered children
  const base = moveIdx * 10;
  let ncand = 0;
  const cb = corner * 18, ub = ud * 18, sb = sp * 18;
  for (const m of P2_MOVES) {
    const face = (m / 3) | 0, axis = face % 3;
    let cost = 1, childAxis2 = false;
    if (isRoot) {
      if (p1LastMove >= 0) {
        const pf = (p1LastMove / 3) | 0;
        if (face === pf) { if (cancels(p1LastMove, m)) continue; cost = 0; childAxis2 = p1LastAxis2; }
        else if (axis === pf % 3) childAxis2 = true;
      }
    } else {
      if (face === prevFace) continue;
      if (prevFace >= 0 && axis === prevFace % 3) { if (face < prevFace) continue; if (prevAxis2) continue; childAxis2 = true; }
    }
    const ncorner = cornerMove[cb + m], nud = udEdgeMove[ub + m], nsp = slicePermMove[sb + m];
    let ch = Math.max(pCornerSP[ncorner * 24 + nsp], pEdgeSP[nud * 24 + nsp]);
    if (depthEff + cost + ch > bound) continue;
    const cIdx = hLookup(ncorner, nud, nsp);
    ch = Math.max(ch, cIdx >= 0 ? hDist[cIdx] : P2BFS_DEPTH + 1);
    if (depthEff + cost + ch > bound) continue;
    cand2Move[base + ncand] = m; cand2Corner[base + ncand] = ncorner; cand2Ud[base + ncand] = nud; cand2Sp[base + ncand] = nsp;
    cand2Cost[base + ncand] = cost; cand2Axis2[base + ncand] = childAxis2 ? 1 : 0;
    cand2Key[base + ncand] = (depthEff + cost + ch) * 64 + ch;
    ncand++;
  }
  // insertion sort candidate indices by key
  for (let i = 0; i < ncand; i++) cand2Idx[base + i] = i;
  for (let i = 1; i < ncand; i++) {
    const v = cand2Idx[base + i], kv = cand2Key[base + v];
    let j = i - 1;
    while (j >= 0 && cand2Key[base + cand2Idx[base + j]] > kv) { cand2Idx[base + j + 1] = cand2Idx[base + j]; j--; }
    cand2Idx[base + j + 1] = v;
  }
  for (let ii = 0; ii < ncand; ii++) {
    const i = cand2Idx[base + ii];
    const m = cand2Move[base + i];
    p2Moves[moveIdx] = m;
    const res = phase2DFS(cand2Corner[base + i], cand2Ud[base + i], cand2Sp[base + i], moveIdx + 1, depthEff + cand2Cost[base + i], bound, (m / 3) | 0, cand2Axis2[base + i] === 1, false);
    if (res === 1) {
      if (useMemo) memo.set(key, { lb: foundEff - depthEff, d: foundEff - depthEff, moves: Int8Array.from(p2Moves.subarray(moveIdx, foundLen)) });
      return 1;
    }
    if (res === -1) return -1;
  }
  const proven = bound - depthEff + 1;
  if (useMemo && (lbMemo === undefined || proven > lbMemo)) memo.set(key, { lb: proven });
  return 0;
}


function tryPhase2(p1Len) {
  reconstructEp(p1Len);
  const corner = curCorner, ud = udEdgeCoord(curEp), sp = slicePermCoord(curEp);
  const maxEff = curCube.bestLen - 1 - p1Len;
  if (maxEff < 0) return true;
  p1LastMove = p1Len > 0 ? p1Moves[p1Len - 1] : -1;
  p1LastAxis2 = p1Len >= 2 && (((p1Moves[p1Len - 1] / 3) | 0) % 3) === (((p1Moves[p1Len - 2] / 3) | 0) % 3);
  let lb = Math.max(pCornerSP[corner * 24 + sp], pEdgeSP[ud * 24 + sp]);
  const hIdx = hLookup(corner, ud, sp);
  lb = Math.max(lb, hIdx >= 0 ? hDist[hIdx] : P2BFS_DEPTH + 1) - 1;
  if (lb < 0) lb = 0;
  const stateKey = (corner * 40320 + ud) * 24 + sp;
  const rootKey = stateKey * 128 + 64 + (p1LastMove + 1) * 2 + (p1LastAxis2 ? 1 : 0);
  const est = p1Len + lb;
  if (est < curOrient.bestEst) curOrient.bestEst = est;
  const rMe = memo.get(rootKey);
  if (rMe && rMe.d !== undefined && rMe.d > maxEff) return true;
  if (rMe && rMe.lb !== undefined) { if (rMe.lb > maxEff) return true; if (rMe.lb > lb) lb = rMe.lb; }
  for (let bound = lb; bound <= maxEff; bound++) {
    const res = phase2DFS(corner, ud, sp, 0, 0, bound, -1, false, true);
    if (res === 1) {
      const merged = mergeMoves([...p1Moves.subarray(0, p1Len), ...p2Moves.subarray(0, foundLen)]);
      if (merged.length < curOrient.bestLen) curOrient.bestLen = merged.length;
      if (merged.length < curCube.bestLen) {
        curCube.bestLen = merged.length;
        curCube.bestMoves = mapMovesBack(merged, curOrient.faceMap, curOrient.inverted);
      }
      return true;
    }
    if (res === -1) return false;
  }
  return true;
}

// ---------- phase 1: resumable single DFS over the phase-1 tree ----------
// One DFS per orientation explores each phase-1 node once (no per-d1
// re-expansion), bounded by the cube's current best total: a node is
// pruned when depth + phase1-heuristic or depth + corner-distance reaches
// the best total. H nodes trigger phase 2 and the DFS then continues past
// them, so longer phase-1 excursions are covered too. The explicit stack
// lives on the orientation object, so a budget abort resumes exactly
// where it stopped. Children are ordered by phase1-heuristic +
// corner phase-2 distance (counting sort, tie-broken by the heuristic).
function makeOrientState() {
  return {
    stackTop: -1,
    stTwist: new Int32Array(64), stFlip: new Int32Array(64), stSlice: new Int32Array(64), stCorner: new Int32Array(64),
    stH: new Int8Array(64), stPrevFace: new Int8Array(64), stPrevAxis2: new Int8Array(64), stMove: new Int8Array(64),
    stEntered: new Int8Array(64), stNcand: new Int8Array(64), stChildIdx: new Int8Array(64),
    candMove: new Int8Array(64 * 18), candTwist: new Int32Array(64 * 18), candFlip: new Int32Array(64 * 18),
    candSlice: new Int32Array(64 * 18), candCorner: new Int32Array(64 * 18), candH: new Int8Array(64 * 18),
    candKey: new Int8Array(64 * 18), candIdx: new Int8Array(64 * 18), candCnt: new Int8Array(64 * 32),
    done: false, d1cap: 0,
  };
}
function runOrientationInner(orient, budget) {
  nodes = 0; nodeBudget = budget;
  curCube = orient.cube; curOrient = orient;
  const st = orient.state;
  if (st.done) return 0;
  if (st.stackTop < 0) {
    st.d1cap = orient.lb;
    st.stackTop = 0;
    st.stTwist[0] = orient.twist; st.stFlip[0] = orient.flip; st.stSlice[0] = orient.slice; st.stCorner[0] = orient.corner;
    st.stH[0] = orient.lb2; st.stPrevFace[0] = -1; st.stPrevAxis2[0] = 0; st.stEntered[0] = 0;
  }
  while (st.stackTop >= 0 && nodes < nodeBudget) {
    const depth = st.stackTop;
    if (!st.stEntered[depth]) {
      if (nodes >= nodeBudget) break;
      nodes++;
      const twist = st.stTwist[depth], flip = st.stFlip[depth], slice = st.stSlice[depth], corner = st.stCorner[depth];
      const bestLen = curCube.bestLen;
      const cd8 = cLookup(twist, flip, slice);
      const fullH = cd8 >= 0 ? Math.max(st.stH[depth], cd8) : Math.max(st.stH[depth], COSET_DEPTH + 1, pTwistFlip[twist * 2048 + flip]);
      if (depth + fullH > st.d1cap || depth + cornerDist[corner] >= bestLen) { st.stackTop--; continue; }
      st.stEntered[depth] = 1;
      if (depth === st.d1cap) {
        if (twist === 0 && flip === 0 && slice === SLICE_GOAL) {
          curCorner = corner;
          for (let i = 1; i <= depth; i++) p1Moves[i - 1] = st.stMove[i];
          if (!tryPhase2(depth)) { st.stEntered[depth] = 0; break; }
        }
        st.stackTop--; continue;
      }
      // generate ordered children
      const base = depth * 18;
      let ncand = 0;
      const tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = corner * 18;
      const prevFace = st.stPrevFace[depth], prevAxis2 = st.stPrevAxis2[depth] === 1;
      const bl = curCube.bestLen;
      const mlist = moveLists[(prevFace + 1) * 2 + (prevAxis2 ? 1 : 0)];
      for (let mi = 0; mi < mlist.length; mi++) {
        const m = mlist[mi];
        const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
        const nh = Math.max(pTwistSlice[nt * 495 + ns], pFlipSlice[nf * 495 + ns]);
        if (depth + 1 + nh > st.d1cap) continue;
        const nc = cornerMove[cb + m];
        const cd = cornerDist[nc];
        if (depth + 1 + cd >= bl) continue;
        st.candMove[base + ncand] = m; st.candTwist[base + ncand] = nt; st.candFlip[base + ncand] = nf; st.candSlice[base + ncand] = ns; st.candCorner[base + ncand] = nc;
        st.candH[base + ncand] = nh; st.candKey[base + ncand] = cd;
        ncand++;
      }
      const cntBase = depth * 32;
      for (let i = 0; i < 16; i++) st.candCnt[cntBase + i] = 0;
      for (let i = 0; i < ncand; i++) st.candCnt[cntBase + st.candH[base + i]]++;
      let off = 0;
      for (let i = 0; i < 16; i++) { const c = st.candCnt[cntBase + i]; st.candCnt[cntBase + i] = off; off += c; }
      for (let i = 0; i < ncand; i++) st.candIdx[base + st.candCnt[cntBase + st.candH[base + i]]++] = i;
      let bstart = 0;
      while (bstart < ncand) {
        let bend = bstart + 1;
        const kv = st.candH[base + st.candIdx[base + bstart]];
        while (bend < ncand && st.candH[base + st.candIdx[base + bend]] === kv) bend++;
        for (let i = bstart + 1; i < bend; i++) {
          const v = st.candIdx[base + i], vv = st.candKey[base + v];
          let j = i - 1;
          while (j >= bstart && st.candKey[base + st.candIdx[base + j]] > vv) { st.candIdx[base + j + 1] = st.candIdx[base + j]; j--; }
          st.candIdx[base + j + 1] = v;
        }
        bstart = bend;
      }
      st.stNcand[depth] = ncand; st.stChildIdx[depth] = 0;
    }
    if (st.stChildIdx[depth] < st.stNcand[depth]) {
      const base = depth * 18;
      const i = st.candIdx[base + st.stChildIdx[depth]++];
      const m = st.candMove[base + i];
      p1Moves[depth] = m;
      const nd = depth + 1;
      st.stMove[nd] = m;
      st.stTwist[nd] = st.candTwist[base + i]; st.stFlip[nd] = st.candFlip[base + i]; st.stSlice[nd] = st.candSlice[base + i]; st.stCorner[nd] = st.candCorner[base + i];
      st.stH[nd] = st.candH[base + i]; st.stPrevFace[nd] = faceOf[m];
      st.stPrevAxis2[nd] = (st.stPrevFace[depth] >= 0 && axisOf[m] === st.stPrevFace[depth] % 3) ? 1 : 0;
      st.stEntered[nd] = 0;
      st.stackTop = nd;
    } else {
      st.stackTop--;
    }
  }
  return nodes;
}
function runOrientation(orient, budget) {
  let used = runOrientationInner(orient, budget);
  const st = orient.state;
  while (st.stackTop < 0 && !st.done && used < budget) {
    st.d1cap++;
    if (st.d1cap >= orient.cube.bestLen) { st.done = true; break; }
    st.stackTop = 0;
    st.stTwist[0] = orient.twist; st.stFlip[0] = orient.flip; st.stSlice[0] = orient.slice; st.stCorner[0] = orient.corner;
    st.stH[0] = orient.lb2; st.stPrevFace[0] = -1; st.stPrevAxis2[0] = 0; st.stEntered[0] = 0;
    used += runOrientationInner(orient, budget - used);
  }
  return used;
}

// ---------- orientations: 3 axes x {cube, inverse} ----------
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
  const perm = new Int8Array(54);
  for (let i = 0; i < 54; i++) {
    const p = FL_POS[i], n = FL_NOR[i];
    let q = p, m = n;
    for (let k = 0; k < 3; k++) { q = rot(q); m = rot(m); }
    perm[i] = FL_INDEX.get(q.join(',') + '|' + m.join(','));
  }
  return perm;
}
const ROT_X = (v) => [v[0], v[2], -v[1]];
const ROT_Z = (v) => [-v[1], v[0], v[2]];
const AXES = [
  { perm: null, faceMap: [0, 1, 2, 3, 4, 5], letterMap: null },
  { perm: rotationPerm(ROT_X), faceMap: [2, 1, 3, 5, 4, 0], letterMap: { U: 'B', R: 'R', F: 'U', D: 'F', L: 'L', B: 'D' } },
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

// ---------- main ----------
const ids = readdirSync(I).sort();
const cubes = ids.map((id, idx) => {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = { idx, bestLen: 99, bestMoves: null, orientations: [] };
  for (const ax of AXES) {
    const cubie = parseFacelets(rotateFacelets(facelets, ax));
    for (const inverted of [false, true]) {
      const c = inverted ? inverseCube(cubie) : cubie;
      const twist = twistCoord(c.co), flip = flipCoord(c.eo), slice = sliceCoord(c.ep);
      const lb2 = Math.max(pTwistSlice[twist * 495 + slice], pFlipSlice[flip * 495 + slice]);
      const lb = Math.max(lb2, pTwistFlip[twist * 2048 + flip]);
      cube.orientations.push({ cube, cubie: c, twist, flip, slice, corner: cornerCoord(c.cp), lb, lb2, faceMap: ax.faceMap, inverted, bestLen: 99, bestEst: 99, state: makeOrientState() });
    }
  }
  cube.orientations.sort((a, b) => a.lb - b.lb);
  return cube;
});

const TOTAL_CAP = 24000000;
let totalNodes = 0;
function runRound(budgetFor, topK) {
  const order = [...cubes].sort((a, b) => (b.bestLen - a.bestLen) || (a.idx - b.idx));
  for (const cube of order) {
    const budget = budgetFor(cube);
    if (budget <= 0) continue;
    const orients = [...cube.orientations].sort((a, b) => (a.bestEst - b.bestEst) || (a.bestLen - b.bestLen) || (a.lb - b.lb)).slice(0, topK);
    for (const orient of orients) {
      if (orient.state.done) continue;
      const b = Math.min(budget, TOTAL_CAP - totalNodes);
      if (b <= 0) return;
      totalNodes += runOrientation(orient, b);
      if (totalNodes >= TOTAL_CAP) return;
    }
  }
}
runRound(() => 150000, 6);
for (let round = 0; round < 40 && totalNodes < TOTAL_CAP; round++) {
  let active = false;
  const topK = round === 0 ? 2 : 1;
  runRound((cube) => {
    const len = cube.bestLen;
    let b = 0;
    if (round === 0) {
      if (len >= 20) b = 400000;
      else if (len === 19) b = 400000;
      else if (len === 18) b = 250000;
      else if (len === 17) b = 150000;
      else if (len === 16) b = 100000;
      else if (len === 15) b = 40000;
    } else {
      if (len >= 20) b = 3500000;
      else if (len === 19) b = 1000000;
      else if (len === 18) b = 400000;
      else if (len === 17) b = 200000;
      else if (len === 16) b = 80000;
      else if (len === 15) b = 40000;
    }
    if (b > 0 && cube.orientations.some((o) => !o.state.done)) active = true;
    return b;
  }, topK);
  if (!active) break;
}
// fallback: guarantee a solution for every cube
for (const cube of cubes) {
  let guard = 0;
  while (!cube.bestMoves && guard++ < 60) {
    for (const orient of cube.orientations) runOrientation(orient, 500000);
  }
}
const NAMES = ['U', 'R', 'F', 'D', 'L', 'B'];
ids.forEach((id, i) => {
  mkdirSync(join(O, id), { recursive: true });
  const text = cubes[i].bestMoves.map((m) => NAMES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
  writeFileSync(join(O, id, 'solution.txt'), text + '\n');
});
