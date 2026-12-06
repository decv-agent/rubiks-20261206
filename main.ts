// Rubik's Cube solver (make.fun rubiks-cube-solver-01): WebAssembly build of
// wasm/solver.c (two-phase Kociemba search with exact symmetry-reduced
// phase-1 distances; node-budgeted at 42M nodes, never wall-clock). The
// v3.1 speed pass radix-sorts the phase-1 table BFS frontiers and drops
// the pattern-database builds whose only consumers were disabled
// excursion searches, bringing the whole set under ~23s CPU; the WASM
// module ships brotli-packed and is inflated at startup. If the WASM
// module cannot run or its output fails verification, a pure-TypeScript
// two-phase solver (same algorithm family, independently implemented)
// produces the output. Both paths are deterministic: two runs write
// byte-identical files.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { brotliDecompressSync } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const WASM_CAP = 42000000n;
const WASM_BR_B64 = [
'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',
'eRTi2N8=',
].join('');
const NAMES = ['U', 'R', 'F', 'D', 'L', 'B'];

// ---- solution verification (cubie model) ----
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
const MOVES: any[] = [];
for (let f = 0; f < 6; f++) {
  let c: any = { cp: [0,1,2,3,4,5,6,7], co: [0,0,0,0,0,0,0,0], ep: [0,1,2,3,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] };
  for (let p = 0; p < 3; p++) { c = mulC(c, BASIC[f]); MOVES.push(c); }
}
function mulC(c: any, m: any) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const f = m.cp[i]; cp[i] = c.cp[f]; co[i] = (c.co[f] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = m.ep[i]; ep[i] = c.ep[f]; eo[i] = (c.eo[f] + m.eo[i]) & 1; }
  return { cp, co, ep, eo };
}
function parseFacelets(s: string) {
  const F = 'URFDLB';
  const key3 = (a: string, b: string, c: string) => [F.indexOf(a), F.indexOf(b), F.indexOf(c)].sort((x, y) => x - y).join(',');
  const key2 = (a: string, b: string) => [F.indexOf(a), F.indexOf(b)].sort((x, y) => x - y).join(',');
  const cmap = new Map<string, number>(), emap = new Map<string, number>();
  CCOL.forEach((c, i) => cmap.set(key3(c[0], c[1], c[2]), i));
  ECOL.forEach((c, i) => emap.set(key2(c[0], c[1]), i));
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const c0 = s[CF[i][0]], c1 = s[CF[i][1]], c2 = s[CF[i][2]];
    cp[i] = cmap.get(key3(c0, c1, c2));
    co[i] = (c0 === 'U' || c0 === 'D') ? 0 : (c1 === 'U' || c1 === 'D') ? 1 : 2;
  }
  for (let i = 0; i < 12; i++) {
    const c0 = s[EF[i][0]], c1 = s[EF[i][1]];
    ep[i] = emap.get(key2(c0, c1));
    eo[i] = ep[i] >= 8 ? ((c0 === 'F' || c0 === 'B') ? 0 : 1) : ((c0 === 'U' || c0 === 'D') ? 0 : 1);
  }
  return { cp, co, ep, eo };
}
function verifySolution(facelets: string, moves: number[]): boolean {
  let c: any = parseFacelets(facelets);
  for (const m of moves) { if (m < 0 || m > 17) return false; c = mulC(c, MOVES[m]); }
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function runWasm(ids: string[]): boolean {
  try {
    const bytes = brotliDecompressSync(Buffer.from(WASM_BR_B64, 'base64'));
    const mod = new WebAssembly.Module(bytes);
    const inst = new WebAssembly.Instance(mod, {});
    const ex: any = inst.exports;
    const mem = new Uint8Array(ex.memory.buffer);
    const inPtr = ex.getInputPtr();
    const facelets: string[] = [];
    for (let i = 0; i < 10; i++) {
      const txt = readFileSync(join(I, ids[i], 'cube.txt'), 'utf8').trim();
      if (txt.length < 54) return false;
      facelets.push(txt);
      for (let j = 0; j < 54; j++) mem[inPtr + i * 64 + j] = txt.charCodeAt(j);
    }
    ex.initSolver();
    ex.solveAll(WASM_CAP);
    const outPtr = ex.getOutputPtr();
    const out = new Int8Array(ex.memory.buffer);
    const solutions: number[][] = [];
    for (let i = 0; i < 10; i++) {
      const n = out[outPtr + i * 64];
      if (n < 1 || n > 40) return false;
      const moves: number[] = [];
      for (let j = 0; j < n; j++) moves.push(out[outPtr + i * 64 + 1 + j]);
      if (!verifySolution(facelets[i], moves)) return false;
      solutions.push(moves);
    }
    for (let i = 0; i < 10; i++) {
      mkdirSync(join(O, ids[i]), { recursive: true });
      const text = solutions[i].map((m) => NAMES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
      writeFileSync(join(O, ids[i], 'solution.txt'), text + '\n');
    }
    return true;
  } catch {
    return false;
  }
}

function runJsFallback(): void {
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
  const twistMove = new Uint16Array(2187 * 18);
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
  const flipMove = new Uint16Array(2048 * 18);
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
  const sliceMove = new Uint16Array(495 * 18);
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
  const cornerMove = new Uint16Array(40320 * 18);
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
  const udEdgeMove = new Uint16Array(40320 * 18);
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
  const slicePermMove = new Uint16Array(24 * 18);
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
    const qa = new Int32Array(sizeA * sizeB), qb = new Int32Array(sizeA * sizeB);
    let qh = 0, qt = 0;
    dist[goalA * sizeB + goalB] = 0; qa[qt] = goalA; qb[qt] = goalB; qt++;
    const nm = moves.length;
    while (qh < qt) {
      const a = qa[qh], b = qb[qh]; qh++;
      const d = dist[a * sizeB + b] + 1;
      const ab = a * 18, bb = b * 18;
      for (let i = 0; i < nm; i++) {
        const m = moves[i];
        const na = moveA[ab + m], nb = moveB[bb + m];
        const ni = na * sizeB + nb;
        if (dist[ni] < 0) { dist[ni] = d; qa[qt] = na; qb[qt] = nb; qt++; }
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
    const hp = hPack, hs = hSp, hd = hDist, hm = hMove, hmask2 = HMASK, hempty = HEMPTY;
    const cmv = cornerMove, umv = udEdgeMove, smv = slicePermMove;
    const invM = new Int8Array(18); for (let m = 0; m < 18; m++) invM[m] = invMove(m);
    hp[hIndex(0, 0)] = 0; hs[hIndex(0, 0)] = 0; hd[hIndex(0, 0)] = 0; hm[hIndex(0, 0)] = 0;
    qPack[qt] = 0; qSp[qt] = 0; qDist[qt] = 0; qt++;
    while (qh < qt) {
      const pack = qPack[qh], sp = qSp[qh], d = qDist[qh]; qh++;
      if (d === P2BFS_DEPTH) continue;
      const corner = pack >>> 16, ud = pack & 0xFFFF;
      const cb = corner * 18, ub = ud * 18, sb = sp * 18, nd = d + 1;
      for (let pi = 0; pi < P2_MOVES.length; pi++) {
        const m = P2_MOVES[pi];
        const nc = cmv[cb + m], nu = umv[ub + m], ns = smv[sb + m];
        const npack = nc * 65536 + nu;
        let ix = (Math.imul(npack ^ Math.imul(ns + 1, 0x9E3779B1), 2654435761) >>> 0) & hmask2;
        for (;;) {
          const pp = hp[ix];
          if (pp === hempty) { hp[ix] = npack; hs[ix] = ns; hd[ix] = nd; hm[ix] = invM[m]; qPack[qt] = npack; qSp[qt] = ns; qDist[qt] = nd; qt++; break; }
          if (pp === npack && hs[ix] === ns) break;
          ix = (ix + 1) & hmask2;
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
    const qTwist = new Uint16Array(14000000), qFlip = new Uint16Array(14000000), qSlice = new Uint16Array(14000000), qDist = new Uint8Array(14000000);
    let qh = 0, qt = 0;
    const startKey = 494;
    let idx = (Math.imul(startKey ^ (startKey >>> 16), 2654435761) >>> 0) & CMASK; cKey[idx] = startKey; cDist[idx] = 0;
    qTwist[qt] = 0; qFlip[qt] = 0; qSlice[qt] = 494; qDist[qt] = 0; qt++;
    const ck2 = cKey, cd2 = cDist, cm2 = CMASK, ce2 = CEMPTY, tm2 = twistMove, fm2 = flipMove, sm2 = sliceMove;
    while (qh < qt) {
      const twist = qTwist[qh], flip = qFlip[qh], slice = qSlice[qh], d = qDist[qh]; qh++;
      if (d === COSET_DEPTH) continue;
      const tb = twist * 18, fb = flip * 18, sb = slice * 18, nd = d + 1;
      for (let m = 0; m < 18; m++) {
        const nt = tm2[tb + m], nf = fm2[fb + m], ns = sm2[sb + m];
        const nk = (nt * 2048 + nf) * 495 + ns;
        let ix = (Math.imul(nk ^ (nk >>> 16), 2654435761) >>> 0) & cm2;
        for (;;) {
          const k = ck2[ix];
          if (k === ce2) { ck2[ix] = nk; cd2[ix] = nd; qTwist[qt] = nt; qFlip[qt] = nf; qSlice[qt] = ns; qDist[qt] = nd; qt++; break; }
          if (k === nk) break;
          ix = (ix + 1) & cm2;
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
    const ep0 = curOrient.cubie.ep, pm = p1Moves, me = mEp, ce = curEp, te = tmpEp;
    ce[0] = ep0[0]; ce[1] = ep0[1]; ce[2] = ep0[2]; ce[3] = ep0[3]; ce[4] = ep0[4]; ce[5] = ep0[5];
    ce[6] = ep0[6]; ce[7] = ep0[7]; ce[8] = ep0[8]; ce[9] = ep0[9]; ce[10] = ep0[10]; ce[11] = ep0[11];
    for (let i = 0; i < p1Len; i++) {
      const be = pm[i] * 12;
      te[0] = ce[0]; te[1] = ce[1]; te[2] = ce[2]; te[3] = ce[3]; te[4] = ce[4]; te[5] = ce[5];
      te[6] = ce[6]; te[7] = ce[7]; te[8] = ce[8]; te[9] = ce[9]; te[10] = ce[10]; te[11] = ce[11];
      ce[0] = te[me[be]]; ce[1] = te[me[be + 1]]; ce[2] = te[me[be + 2]]; ce[3] = te[me[be + 3]];
      ce[4] = te[me[be + 4]]; ce[5] = te[me[be + 5]]; ce[6] = te[me[be + 6]]; ce[7] = te[me[be + 7]];
      ce[8] = te[me[be + 8]]; ce[9] = te[me[be + 9]]; ce[10] = te[me[be + 10]]; ce[11] = te[me[be + 11]];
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
  const cand2Move = new Int8Array(32 * 10), cand2Corner = new Uint16Array(32 * 10), cand2Ud = new Uint16Array(32 * 10), cand2Sp = new Int8Array(32 * 10);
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
      candMove: new Int8Array(64 * 18), candTwist: new Uint16Array(64 * 18), candFlip: new Uint16Array(64 * 18),
      candSlice: new Uint16Array(64 * 18), candCorner: new Uint16Array(64 * 18), candH: new Int8Array(64 * 18),
      candKey: new Int8Array(64 * 18), candIdx: new Int8Array(64 * 18), candCnt: new Int8Array(64 * 32),
      done: false, d1cap: 0,
    };
  }
  function runOrientationInner(orient, budget) {
    nodes = 0; nodeBudget = budget;
    curCube = orient.cube; curOrient = orient;
    const st = orient.state;
    if (st.done) return 0;
    const sTwist = st.stTwist, sFlip = st.stFlip, sSlice = st.stSlice, sCorner = st.stCorner;
    const sH = st.stH, sPrevFace = st.stPrevFace, sPrevAxis2 = st.stPrevAxis2, sMove = st.stMove;
    const sEntered = st.stEntered, sNcand = st.stNcand, sChildIdx = st.stChildIdx;
    const cMove = st.candMove, cTwist = st.candTwist, cFlip = st.candFlip, cSlice = st.candSlice;
    const cH = st.candH, cIdxA = st.candIdx, cCnt = st.candCnt;
    const tMove = twistMove, fMove = flipMove, slMove = sliceMove, coMove = cornerMove;
    const pTS = pTwistSlice, pFS = pFlipSlice, pTF = pTwistFlip, cDistA = cornerDist;
    const ck = cKey, cdA = cDist, cmask = CMASK, cempty = CEMPTY;
    const mlists = moveLists, fOf = faceOf, aOf = axisOf, pm = p1Moves;
    if (st.stackTop < 0) {
      st.d1cap = orient.lb;
      st.stackTop = 0;
      sTwist[0] = orient.twist; sFlip[0] = orient.flip; sSlice[0] = orient.slice; sCorner[0] = orient.corner;
      sH[0] = orient.lb2; sPrevFace[0] = -1; sPrevAxis2[0] = 0; sEntered[0] = 0;
    }
    const d1cap = st.d1cap;
    let bestLen = curCube.bestLen;
    let stackTop = st.stackTop;
    while (stackTop >= 0 && nodes < nodeBudget) {
      const depth = stackTop;
      if (!sEntered[depth]) {
        if (nodes >= nodeBudget) break;
        nodes++;
        const twist = sTwist[depth], flip = sFlip[depth], slice = sSlice[depth];
        let corner;
        if (depth === 0) corner = sCorner[0];
        else { corner = coMove[sCorner[depth - 1] * 18 + sMove[depth]]; sCorner[depth] = corner; }
        const sh0 = sH[depth];
        const tf = pTF[twist * 2048 + flip];
        const cheap = sh0 > tf ? sh0 : tf;
        if (depth + cheap > d1cap || depth + cDistA[corner] >= bestLen) { stackTop--; continue; }
        const key = (twist * 2048 + flip) * 495 + slice;
        let cix = (Math.imul(key ^ (key >>> 16), 2654435761) >>> 0) & cmask;
        let cd8 = -1;
        for (;;) {
          const kk = ck[cix];
          if (kk === cempty) break;
          if (kk === key) { cd8 = cdA[cix]; break; }
          cix = (cix + 1) & cmask;
        }
        const fullH = cd8 >= 0 ? (cheap > cd8 ? cheap : cd8) : (cheap > COSET_DEPTH + 1 ? cheap : COSET_DEPTH + 1);
        if (depth + fullH > d1cap) { stackTop--; continue; }
        sEntered[depth] = 1;
        if (depth === d1cap) {
          if (twist === 0 && flip === 0 && slice === SLICE_GOAL) {
            curCorner = corner;
            for (let i = 1; i <= depth; i++) pm[i - 1] = sMove[i];
            st.stackTop = stackTop;
            const ok = tryPhase2(depth);
            stackTop = st.stackTop;
            bestLen = curCube.bestLen;
            if (!ok) { sEntered[depth] = 0; break; }
          }
          stackTop--; continue;
        }
        const base = depth * 18;
        let ncand = 0;
        const tb = twist * 18, fb = flip * 18, sb = slice * 18;
        const prevFace = sPrevFace[depth], prevAxis2 = sPrevAxis2[depth] === 1;
        const mlist = mlists[(prevFace + 1) * 2 + (prevAxis2 ? 1 : 0)];
        const nd1 = depth + 1;
        for (let mi = 0; mi < mlist.length; mi++) {
          const m = mlist[mi];
          const nt = tMove[tb + m], nf = fMove[fb + m], ns = slMove[sb + m];
          const h1 = pTS[nt * 495 + ns], h2 = pFS[nf * 495 + ns];
          const nh = h1 > h2 ? h1 : h2;
          if (nd1 + nh > d1cap) continue;
          cMove[base + ncand] = m; cTwist[base + ncand] = nt; cFlip[base + ncand] = nf; cSlice[base + ncand] = ns;
          cH[base + ncand] = nh;
          ncand++;
        }
        const cntBase = depth * 32;
        for (let i = 0; i < 16; i++) cCnt[cntBase + i] = 0;
        for (let i = 0; i < ncand; i++) cCnt[cntBase + cH[base + i]]++;
        let off = 0;
        for (let i = 0; i < 16; i++) { const c = cCnt[cntBase + i]; cCnt[cntBase + i] = off; off += c; }
        for (let i = 0; i < ncand; i++) cIdxA[base + cCnt[cntBase + cH[base + i]]++] = i;
        sNcand[depth] = ncand; sChildIdx[depth] = 0;
      }
      if (sChildIdx[depth] < sNcand[depth]) {
        const base = depth * 18;
        const i = cIdxA[base + sChildIdx[depth]++];
        const m = cMove[base + i];
        pm[depth] = m;
        const nd = depth + 1;
        sMove[nd] = m;
        sTwist[nd] = cTwist[base + i]; sFlip[nd] = cFlip[base + i]; sSlice[nd] = cSlice[base + i];
        sH[nd] = cH[base + i]; sPrevFace[nd] = fOf[m];
        sPrevAxis2[nd] = (sPrevFace[depth] >= 0 && aOf[m] === sPrevFace[depth] % 3) ? 1 : 0;
        sEntered[nd] = 0;
        stackTop = nd;
      } else {
        stackTop--;
      }
    }
    st.stackTop = stackTop;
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

  const TOTAL_CAP = 33000000;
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

}

const ids = readdirSync(I).sort();
if (ids.length !== 10 || !runWasm(ids)) runJsFallback();
