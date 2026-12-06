// Rubik's Cube solver in C (compiled to WebAssembly for the entry, and
// natively for testing). Two-phase (Kociemba) search with:
//  - exact symmetry-reduced phase-1 distances (16 UD symmetries,
//    twist-canonical quotient table built to depth 9),
//  - joint pairwise pruning tables, bidirectional phase-2 frontier
//    (exact distances within 8 of solved) + memoised phase-2 IDA*,
//  - six orientations (three axes x cube/inverse), resumable
//    node-budgeted phase-1 DFS rounds (never the wall clock).
// All tables are built at startup from the cubie move definitions.
#include <stdint.h>
#include <stddef.h>
#ifdef NATIVE_TEST
#include <stdio.h>
#include <time.h>
#endif

#ifndef NATIVE_TEST
void *memset(void *dst, int v, size_t n) { unsigned char *d = (unsigned char *)dst; for (size_t i = 0; i < n; i++) d[i] = (unsigned char)v; return dst; }
void *memcpy(void *dst, const void *src, size_t n) { unsigned char *d = (unsigned char *)dst; const unsigned char *s = (const unsigned char *)src; for (size_t i = 0; i < n; i++) d[i] = s[i]; return dst; }
#endif

// ---------- cubie model ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
static const uint8_t CF[8][3] = {{8,9,20},{6,18,38},{0,36,47},{2,45,11},{29,26,15},{27,44,24},{33,53,42},{35,17,51}};
static const uint8_t EF[12][2] = {{5,10},{7,19},{3,37},{1,46},{32,16},{28,25},{30,43},{34,52},{23,12},{21,41},{50,39},{48,14}};
static const char CCOL[8][4] = {"URF","UFL","ULB","UBR","DFR","DLF","DBL","DRB"};
static const char ECOL[12][3] = {"UR","UF","UL","UB","DR","DF","DL","DB","FR","FL","BL","BR"};
typedef struct { int8_t cp[8], co[8], ep[12], eo[12]; } Cubie;
static const Cubie BASIC[6] = {
  {{3,0,1,2,4,5,6,7},{0,0,0,0,0,0,0,0},{3,0,1,2,4,5,6,7,8,9,10,11},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{4,1,2,0,7,5,6,3},{2,0,0,1,1,0,0,2},{8,1,2,3,11,5,6,7,4,9,10,0},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{1,5,2,3,0,4,6,7},{1,2,0,0,2,1,0,0},{0,9,2,3,4,8,6,7,1,5,10,11},{0,1,0,0,0,1,0,0,1,1,0,0}},
  {{0,1,2,3,5,6,7,4},{0,0,0,0,0,0,0,0},{0,1,2,3,5,6,7,4,8,9,10,11},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{0,2,6,3,4,1,5,7},{0,1,2,0,0,2,1,0},{0,1,10,3,4,5,9,7,8,2,6,11},{0,0,0,0,0,0,0,0,0,0,0,0}},
  {{0,1,3,7,4,5,2,6},{0,0,1,2,0,0,2,1},{0,1,2,11,4,5,6,10,8,9,3,7},{0,0,0,1,0,0,0,1,0,0,1,1}},
};
static void mulC(const Cubie *c, const Cubie *m, Cubie *out) {
  for (int i = 0; i < 8; i++) { int f = m->cp[i]; out->cp[i] = c->cp[f]; out->co[i] = (int8_t)((c->co[f] + m->co[i]) % 3); }
  for (int i = 0; i < 12; i++) { int f = m->ep[i]; out->ep[i] = c->ep[f]; out->eo[i] = (int8_t)((c->eo[f] + m->eo[i]) & 1); }
}
static Cubie IDc;
static Cubie MOVES[18];
static int8_t mCp[18*8], mCo[18*8], mEp[18*12], mEo[18*12];
static int invMove(int m) { return (m / 3) * 3 + (2 - (m % 3)); }
static int8_t faceOf[18], axisOf[18];
static int8_t moveLists[14][18];
static int moveListLen[14];
static int quarters(int m) { return (m % 3) + 1; }
static int cancelsM(int a, int b) { return ((quarters(a) + quarters(b)) & 3) == 0; }

static int sort3key(char a, char b, char c) { // sorted triple as base-6 number over U=0,R=1,F=2,D=3,L=4,B=5
  int x[3] = {0,0,0};
  const char *F = "URFDLB";
  char in[3] = {a,b,c};
  for (int i = 0; i < 3; i++) { for (int j = 0; j < 6; j++) if (F[j] == in[i]) x[i] = j; }
  for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) if (x[j] < x[i]) { int t = x[i]; x[i] = x[j]; x[j] = t; }
  return x[0] * 36 + x[1] * 6 + x[2];
}
static int sort2key(char a, char b) {
  const char *F = "URFDLB"; int x = 0, y = 0;
  for (int j = 0; j < 6; j++) { if (F[j] == a) x = j; if (F[j] == b) y = j; }
  if (y < x) { int t = x; x = y; y = t; }
  return x * 6 + y;
}
static void parseFacelets(const char *s, Cubie *out) {
  static int cmap[216], emap[36];
  static int initDone = 0;
  if (!initDone) {
    for (int i = 0; i < 216; i++) cmap[i] = -1;
    for (int i = 0; i < 36; i++) emap[i] = -1;
    for (int i = 0; i < 8; i++) cmap[sort3key(CCOL[i][0], CCOL[i][1], CCOL[i][2])] = i;
    for (int i = 0; i < 12; i++) emap[sort2key(ECOL[i][0], ECOL[i][1])] = i;
    initDone = 1;
  }
  for (int i = 0; i < 8; i++) {
    char c0 = s[CF[i][0]], c1 = s[CF[i][1]], c2 = s[CF[i][2]];
    out->cp[i] = (int8_t)cmap[sort3key(c0, c1, c2)];
    out->co[i] = (c0 == 'U' || c0 == 'D') ? 0 : (c1 == 'U' || c1 == 'D') ? 1 : 2;
  }
  for (int i = 0; i < 12; i++) {
    char c0 = s[EF[i][0]], c1 = s[EF[i][1]];
    out->ep[i] = (int8_t)emap[sort2key(c0, c1)];
    if (out->ep[i] >= 8) out->eo[i] = (c0 == 'F' || c0 == 'B') ? 0 : 1;
    else out->eo[i] = (c0 == 'U' || c0 == 'D') ? 0 : 1;
  }
}
static void cubieToFacelets(const Cubie *c, char *f) {
  for (int i = 0; i < 54; i++) f[i] = '?';
  f[4] = 'U'; f[13] = 'R'; f[22] = 'F'; f[31] = 'D'; f[40] = 'L'; f[49] = 'B';
  for (int i = 0; i < 8; i++) for (int j = 0; j < 3; j++) f[CF[i][j]] = CCOL[c->cp[i]][(j - c->co[i] + 3) % 3];
  for (int i = 0; i < 12; i++) { f[EF[i][0]] = ECOL[c->ep[i]][c->eo[i]]; f[EF[i][1]] = ECOL[c->ep[i]][1 - c->eo[i]]; }
}
static void inverseCube(const Cubie *c, Cubie *out) {
  for (int i = 0; i < 8; i++) { out->cp[c->cp[i]] = (int8_t)i; out->co[c->cp[i]] = (int8_t)((3 - c->co[i]) % 3); }
  for (int i = 0; i < 12; i++) { out->ep[c->ep[i]] = (int8_t)i; out->eo[c->ep[i]] = c->eo[i]; }
}

// ---------- coordinates ----------
static int twistCoord(const int8_t *co) { int t = 0; for (int i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
static int flipCoord(const int8_t *eo) { int t = 0; for (int i = 0; i < 11; i++) t = t * 2 + eo[i]; return t; }
static int Cnk[13][13];
static int cnk(int n, int k) { return (k < 0 || k > n) ? 0 : Cnk[n][k]; }
static int sliceCoord(const int8_t *ep) { int r = 0, k = 0; for (int i = 0; i < 12; i++) if (ep[i] >= 8) { r += cnk(i, k + 1); k++; } return r; }
#define SLICE_GOAL 494
static const int FACT[9] = {1,1,2,6,24,120,720,5040,40320};
static int POP8[256];
static int rank8(const int8_t *p) {
  int r = 0, mask = 0;
  for (int i = 0; i < 8; i++) { int v = p[i]; r = r * (8 - i) + v - POP8[mask & ((1 << v) - 1)]; mask |= 1 << v; }
  return r;
}
static int rank4(int a, int b, int c, int d) {
  int r = 0;
  r = r * 4 + ((b < a) + (c < a) + (d < a));
  r = r * 3 + ((c < b) + (d < b));
  r = r * 2 + (d < c);
  return r;
}
static void unrank8(int r, int8_t *out) {
  int mask = 0xFF;
  for (int i = 0; i < 8; i++) {
    int f = FACT[7 - i]; int idx = r / f; r -= idx * f;
    int v = 0;
    for (;;) { if (mask & (1 << v)) { if (idx == 0) break; idx--; } v++; }
    out[i] = (int8_t)v; mask &= ~(1 << v);
  }
}
static void unrank4(int r, int8_t *out) {
  int avail[4] = {0,1,2,3};
  for (int i = 0; i < 4; i++) { int f = FACT[3 - i]; int idx = r / f; r -= idx * f; out[i] = (int8_t)avail[idx]; for (int j = idx; j < 3; j++) avail[j] = avail[j+1]; }
}
static int cornerCoord(const int8_t *cp) { return rank8(cp); }
static int udEdgeCoord(const int8_t *ep) { return rank8(ep); }
static int slicePermCoord(const int8_t *ep) { return rank4(ep[8]-8, ep[9]-8, ep[10]-8, ep[11]-8); }

static const int P2_MOVES[10] = {0,1,2,9,10,11,4,7,13,16};

// ---------- move tables ----------
static uint16_t twistMove[2187*18], flipMove[2048*18], sliceMove[495*18];
static uint16_t cornerMove[40320*18], udEdgeMove[40320*18], slicePermMove[24*18];
static void buildMoveTables(void) {
  int8_t co[8];
  for (int t = 0; t < 2187; t++) {
    int x = t, s = 0;
    for (int i = 6; i >= 0; i--) { co[i] = (int8_t)(x % 3); s += co[i]; x /= 3; }
    co[7] = (int8_t)((3 - (s % 3)) % 3);
    for (int m = 0; m < 18; m++) {
      int nt = 0; int b = m * 8;
      for (int i = 0; i < 7; i++) nt = nt * 3 + ((co[mCp[b+i]] + mCo[b+i]) % 3);
      twistMove[t*18+m] = (uint16_t)nt;
    }
  }
  int8_t eo[12];
  for (int f = 0; f < 2048; f++) {
    int x = f, s = 0;
    for (int i = 10; i >= 0; i--) { eo[i] = (int8_t)(x & 1); s += eo[i]; x >>= 1; }
    eo[11] = (int8_t)(s & 1);
    for (int m = 0; m < 18; m++) {
      int nf = 0; int b = m * 12;
      for (int i = 0; i < 11; i++) nf = nf * 2 + (eo[mEp[b+i]] ^ mEo[b+i]);
      flipMove[f*18+m] = (uint16_t)nf;
    }
  }
  {
    int8_t ep[12]; int pos[4];
    for (int r0 = 0; r0 < 495; r0++) {
      int r = r0;
      for (int k = 3; k >= 0; k--) { int p = k; while (cnk(p+1, k+1) <= r) p++; pos[k] = p; r -= cnk(p, k+1); }
      int si = 8, ui = 0;
      for (int i = 0; i < 12; i++) { int in = 0; for (int k = 0; k < 4; k++) if (pos[k] == i) in = 1; ep[i] = (int8_t)(in ? si++ : ui++); }
      for (int m = 0; m < 18; m++) {
        int nr = 0, k = 0; int b = m * 12;
        for (int i = 0; i < 12; i++) if (ep[mEp[b+i]] >= 8) { nr += cnk(i, k+1); k++; }
        sliceMove[r0*18+m] = (uint16_t)nr;
      }
    }
  }
  {
    int8_t cp[8], nc[8];
    for (int c = 0; c < 40320; c++) {
      unrank8(c, cp);
      for (int m = 0; m < 18; m++) { int b = m * 8; for (int i = 0; i < 8; i++) nc[i] = cp[mCp[b+i]]; cornerMove[c*18+m] = (uint16_t)rank8(nc); }
    }
  }
  {
    int8_t ep[12], nu[8];
    ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
    for (int c = 0; c < 40320; c++) {
      unrank8(c, nu); for (int i = 0; i < 8; i++) ep[i] = nu[i];
      for (int pi = 0; pi < 10; pi++) { int m = P2_MOVES[pi]; int b = m * 12; for (int i = 0; i < 8; i++) nu[i] = ep[mEp[b+i]]; udEdgeMove[c*18+m] = (uint16_t)rank8(nu); }
    }
  }
  {
    int8_t ep[12], sp[4];
    for (int i = 0; i < 8; i++) ep[i] = (int8_t)i;
    for (int c = 0; c < 24; c++) {
      unrank4(c, sp);
      ep[8] = (int8_t)(sp[0]+8); ep[9] = (int8_t)(sp[1]+8); ep[10] = (int8_t)(sp[2]+8); ep[11] = (int8_t)(sp[3]+8);
      for (int pi = 0; pi < 10; pi++) { int m = P2_MOVES[pi]; int b = m * 12; slicePermMove[c*18+m] = (uint16_t)rank4(ep[mEp[b+8]]-8, ep[mEp[b+9]]-8, ep[mEp[b+10]]-8, ep[mEp[b+11]]-8); }
    }
  }
}

// ---------- pruning tables (joint BFS) ----------
static int8_t pTwistSlice[2187*495], pFlipSlice[2048*495], pTwistFlip[2187*2048];
static int8_t pCornerSP[40320*24], pEdgeSP[40320*24], cornerDist[40320];
static int32_t h1FA[8400000], h1FB[8400000];
#define bfsQueue h1FA
static void bfs2(int sizeA, const uint16_t *moveA, int sizeB, const uint16_t *moveB, int goalA, int goalB, const int *moves, int nm, int8_t *dist) {
  int total = sizeA * sizeB;
  for (int i = 0; i < total; i++) dist[i] = -1;
  int qh = 0, qt = 0;
  dist[goalA*sizeB+goalB] = 0; bfsQueue[qt++] = (int)(((uint32_t)goalA << 16) | (uint32_t)goalB);
  while (qh < qt) {
    uint32_t cur = (uint32_t)bfsQueue[qh++]; int a = (int)(cur >> 16), b = (int)(cur & 0xFFFF); int d = dist[a*sizeB+b] + 1;
    int ab = a * 18, bb = b * 18;
    for (int i = 0; i < nm; i++) { int m = moves[i]; int na = moveA[ab+m], nb = moveB[bb+m]; int ni = na * sizeB + nb; if (dist[ni] < 0) { dist[ni] = (int8_t)d; bfsQueue[qt++] = (int)(((uint32_t)na << 16) | (uint32_t)nb); } }
  }
}
static void bfs1(int size, const uint16_t *move, int goal, const int *moves, int nm, int8_t *dist) {
  for (int i = 0; i < size; i++) dist[i] = -1;
  int qh = 0, qt = 0;
  dist[goal] = 0; bfsQueue[qt++] = goal;
  while (qh < qt) {
    int cur = bfsQueue[qh++]; int d = dist[cur] + 1; int b = cur * 18;
    for (int i = 0; i < nm; i++) { int ni = move[b+moves[i]]; if (dist[ni] < 0) { dist[ni] = (int8_t)d; bfsQueue[qt++] = ni; } }
  }
}

// ---------- bidirectional phase-2 table: exact distances within 8 ----------
#define P2BFS_DEPTH 8
#define HSIZE (1<<23)
#define HMASK (HSIZE-1)
#define HEMPTY 0xFFFFFFFFu
static uint32_t hPack[HSIZE];
static int8_t hSp[HSIZE], hDist[HSIZE], hMove[HSIZE];
static inline int hIndex(uint32_t pack, int sp) {
  uint32_t x = (pack ^ (uint32_t)((sp + 1) * 0x9E3779B1u)) * 2654435761u;
  return (int)(x & HMASK);
}
static inline int hLookup(int corner, int ud, int sp) {
  uint32_t pack = (uint32_t)(corner * 65536 + ud);
  int idx = hIndex(pack, sp);
  for (;;) {
    uint32_t p = hPack[idx];
    if (p == HEMPTY) return -1;
    if (p == pack && hSp[idx] == sp) return idx;
    idx = (idx + 1) & HMASK;
  }
}
static void buildPhase2Frontier(void) {
  for (int i = 0; i < HSIZE; i++) hPack[i] = HEMPTY;
  uint32_t *qPack = (uint32_t *)h1FA;
  int32_t *qSD = h1FB;
  int qh = 0, qt = 0;
  int i0 = hIndex(0, 0); hPack[i0] = 0; hSp[i0] = 0; hDist[i0] = 0; hMove[i0] = 0;
  qPack[qt] = 0; qSD[qt] = 0; qt++;
  int8_t invM[18]; for (int m = 0; m < 18; m++) invM[m] = (int8_t)invMove(m);
  while (qh < qt) {
    uint32_t pack = qPack[qh]; int sp = qSD[qh] & 0xFF, d = qSD[qh] >> 8; qh++;
    if (d == P2BFS_DEPTH) continue;
    int corner = (int)(pack >> 16), ud = (int)(pack & 0xFFFF);
    int cb = corner * 18, ub = ud * 18, sb = sp * 18, nd = d + 1;
    for (int pi = 0; pi < 10; pi++) {
      int m = P2_MOVES[pi];
      int nc = cornerMove[cb+m], nu = udEdgeMove[ub+m], ns = slicePermMove[sb+m];
      uint32_t npack = (uint32_t)(nc * 65536 + nu);
      int ix = hIndex(npack, ns);
      for (;;) {
        uint32_t pp = hPack[ix];
        if (pp == HEMPTY) { hPack[ix] = npack; hSp[ix] = (int8_t)ns; hDist[ix] = (int8_t)nd; hMove[ix] = invM[m]; qPack[qt] = npack; qSD[qt] = ns | (nd << 8); qt++; break; }
        if (pp == npack && hSp[ix] == ns) break;
        ix = (ix + 1) & HMASK;
      }
    }
  }
}

// ---------- symmetries (16 UD-axis automorphisms) ----------
static int8_t FL_POS[54][3], FL_NOR[54][3];
static const int8_t NORV[6][3] = {{0,1,0},{1,0,0},{0,0,1},{0,-1,0},{-1,0,0},{0,0,-1}};
static void buildFaceletGeom(void) {
  int idx = 0;
  for (int face = 0; face < 6; face++) for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) {
    int8_t p[3];
    if (face == 0) { p[0] = (int8_t)(c-1); p[1] = 1; p[2] = (int8_t)(r-1); }
    else if (face == 1) { p[0] = 1; p[1] = (int8_t)(1-r); p[2] = (int8_t)(1-c); }
    else if (face == 2) { p[0] = (int8_t)(c-1); p[1] = (int8_t)(1-r); p[2] = 1; }
    else if (face == 3) { p[0] = (int8_t)(c-1); p[1] = -1; p[2] = (int8_t)(1-r); }
    else if (face == 4) { p[0] = -1; p[1] = (int8_t)(1-r); p[2] = (int8_t)(c-1); }
    else { p[0] = (int8_t)(1-c); p[1] = (int8_t)(1-r); p[2] = -1; }
    FL_POS[idx][0] = p[0]; FL_POS[idx][1] = p[1]; FL_POS[idx][2] = p[2];
    FL_NOR[idx][0] = NORV[face][0]; FL_NOR[idx][1] = NORV[face][1]; FL_NOR[idx][2] = NORV[face][2];
    idx++;
  }
}
static int flFast[162];
static int dirIdxOf(int dx, int dy, int dz) { return dx == 1 ? 0 : dx == -1 ? 1 : dy == 1 ? 2 : dy == -1 ? 3 : dz == 1 ? 4 : 5; }
static int flIndexOf(const int8_t *p, const int8_t *n) {
  return flFast[(((p[0]+1)*3 + (p[1]+1))*3 + (p[2]+1))*6 + dirIdxOf(n[0], n[1], n[2])];
}
static void buildFlFast(void) {
  for (int i = 0; i < 162; i++) flFast[i] = -1;
  for (int i = 0; i < 54; i++) flFast[(((FL_POS[i][0]+1)*3 + (FL_POS[i][1]+1))*3 + (FL_POS[i][2]+1))*6 + dirIdxOf(FL_NOR[i][0], FL_NOR[i][1], FL_NOR[i][2])] = i;
}
typedef struct { int8_t perm[3], signs[3]; } SymMat;
static SymMat udMats[16];
static int NSYM = 0;
static void applyM(const SymMat *M, const int8_t *v, int8_t *out) {
  out[0] = (int8_t)(M->signs[0] * v[M->perm[0]]);
  out[1] = (int8_t)(M->signs[1] * v[M->perm[1]]);
  out[2] = (int8_t)(M->signs[2] * v[M->perm[2]]);
}
static const char FACE_LETTERS[7] = "URFDLB";
static char colorMapOf(const SymMat *M, char ch) {
  int fi = 0; for (int i = 0; i < 6; i++) if (FACE_LETTERS[i] == ch) fi = i;
  int8_t out[3]; applyM(M, NORV[fi], out);
  for (int i = 0; i < 6; i++) if (NORV[i][0]==out[0] && NORV[i][1]==out[1] && NORV[i][2]==out[2]) return FACE_LETTERS[i];
  return '?';
}
static void symFacelets(const char *in, const SymMat *M, char *out) {
  char cmap[6];
  for (int i = 0; i < 6; i++) cmap[i] = colorMapOf(M, FACE_LETTERS[i]);
  for (int i = 0; i < 54; i++) {
    int8_t q[3], n[3];
    applyM(M, FL_POS[i], q); applyM(M, FL_NOR[i], n);
    int j = flIndexOf(q, n);
    int ci = 0; for (int k = 0; k < 6; k++) if (FACE_LETTERS[k] == in[i]) ci = k;
    out[j] = cmap[ci];
  }
}
static void symCubie(const Cubie *c, const SymMat *M, Cubie *out) {
  char f[54], g[54];
  cubieToFacelets(c, f); symFacelets(f, M, g); parseFacelets(g, out);
}
static uint16_t twistSym[16][2187], sliceSym[16][495];
static uint16_t flipPerm[16][2048], flipMask[16][495];
static int8_t edgePc[16][12];
static const int8_t EDGE_POS[12][3] = {{1,1,0},{0,1,1},{-1,1,0},{0,1,-1},{1,-1,0},{0,-1,1},{-1,-1,0},{0,-1,-1},{1,0,1},{-1,0,1},{-1,0,-1},{1,0,-1}};
static void cubieFromTwist(int t, Cubie *c) {
  for (int i = 0; i < 8; i++) c->cp[i] = (int8_t)i;
  for (int i = 0; i < 12; i++) { c->ep[i] = (int8_t)i; c->eo[i] = 0; }
  int x = t, s = 0;
  for (int i = 6; i >= 0; i--) { c->co[i] = (int8_t)(x % 3); s += c->co[i]; x /= 3; }
  c->co[7] = (int8_t)((3 - (s % 3)) % 3);
}
static void cubieFromSlice(int r0, Cubie *c) {
  for (int i = 0; i < 8; i++) { c->cp[i] = (int8_t)i; c->co[i] = 0; }
  for (int i = 0; i < 12; i++) c->eo[i] = 0;
  int pos[4]; int r = r0;
  for (int k = 3; k >= 0; k--) { int p = k; while (cnk(p+1, k+1) <= r) p++; pos[k] = p; r -= cnk(p, k+1); }
  int si = 8, ui = 0;
  for (int i = 0; i < 12; i++) { int in = 0; for (int k = 0; k < 4; k++) if (pos[k] == i) in = 1; c->ep[i] = (int8_t)(in ? si++ : ui++); }
}
static uint32_t rngState = 123456789u;
static uint32_t rnd32(void) { rngState = rngState * 1664525u + 1013904223u; return rngState >> 8; }
static int useReduced = 0;
static void buildSymmetries(void) {
  buildFaceletGeom();
  buildFlFast();
  static const int8_t perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  NSYM = 0;
  for (int pi = 0; pi < 6; pi++) for (int mask = 0; mask < 8; mask++) {
    SymMat M;
    M.perm[0] = perms[pi][0]; M.perm[1] = perms[pi][1]; M.perm[2] = perms[pi][2];
    M.signs[0] = (mask & 1) ? -1 : 1; M.signs[1] = (mask & 2) ? -1 : 1; M.signs[2] = (mask & 4) ? -1 : 1;
    int8_t yv[3] = {0,1,0}, yo[3]; applyM(&M, yv, yo);
    if (yo[0] == 0 && yo[2] == 0) udMats[NSYM++] = M;
  }
  // NSYM must be 16; s=0 is identity (perm 012, signs 111)
  for (int s = 0; s < NSYM; s++) {
    const SymMat *M = &udMats[s];
    Cubie c, sc;
    for (int t = 0; t < 2187; t++) { cubieFromTwist(t, &c); symCubie(&c, M, &sc); twistSym[s][t] = (uint16_t)twistCoord(sc.co); }
    for (int r = 0; r < 495; r++) { cubieFromSlice(r, &c); symCubie(&c, M, &sc); sliceSym[s][r] = (uint16_t)sliceCoord(sc.ep); }
    for (int i = 0; i < 12; i++) {
      int8_t q[3]; applyM(M, EDGE_POS[i], q);
      int found = -1;
      for (int j = 0; j < 12; j++) if (EDGE_POS[j][0]==q[0] && EDGE_POS[j][1]==q[1] && EDGE_POS[j][2]==q[2]) found = j;
      edgePc[s][i] = (int8_t)found;
    }
    int isSwap = (M->perm[0] == 2 && M->perm[2] == 0);
    for (int f = 0; f < 2048; f++) {
      int8_t eo[12]; int x = f, sum = 0;
      for (int i = 10; i >= 0; i--) { eo[i] = (int8_t)(x & 1); sum += eo[i]; x >>= 1; }
      eo[11] = (int8_t)(sum & 1);
      int8_t peo[12];
      for (int i = 0; i < 12; i++) peo[edgePc[s][i]] = eo[i];
      flipPerm[s][f] = (uint16_t)flipCoord(peo);
    }
    for (int r = 0; r < 495; r++) {
      Cubie cc; cubieFromSlice(r, &cc);
      int maskv = 0;
      if (isSwap) {
        for (int i = 0; i < 12; i++) {
          int delta = ((i >= 8) ^ (cc.ep[i] >= 8)) ? 1 : 0;
          int np = edgePc[s][i];
          if (delta && np <= 10) maskv |= (1 << (10 - np));
        }
      }
      flipMask[s][r] = (uint16_t)maskv;
    }
  }
  // verify: twist/slice independence + flip formula on random scrambles
  int bad = 0;
  rngState = 424242u;
  for (int trial = 0; trial < 300 && !bad; trial++) {
    Cubie c = IDc, tmp;
    for (int k = 0; k < 20; k++) { mulC(&c, &MOVES[rnd32() % 18], &tmp); c = tmp; }
    int t = twistCoord(c.co), f = flipCoord(c.eo), sl = sliceCoord(c.ep);
    for (int s = 0; s < NSYM; s++) {
      Cubie sc; symCubie(&c, &udMats[s], &sc);
      int pf = flipPerm[s][f] ^ flipMask[s][sl];
      if (twistCoord(sc.co) != twistSym[s][t] || sliceCoord(sc.ep) != sliceSym[s][sl] || flipCoord(sc.eo) != pf) { bad = 1; break; }
    }
  }
  useReduced = (NSYM == 16 && !bad);
}

// ---------- symmetry-reduced exact phase-1 table (depth 9) ----------
static uint8_t twistClass[2187], twistSymIdx[2187];
static uint8_t twistCandCount[2187], twistCandSyms[2187][16];
static uint16_t twistRepVal[256];
static int NTWISTCLASS = 0;
static uint8_t twistRepMoveC[256][18];
static uint16_t twistRepMoveT[256][18];
#define H1_DEPTH 9
#define H1_MISS 255
static uint8_t h1dist[170311680];
static int h1Size = 0;
// Canonical index: lexicographic minimum of (twist', flip', slice') over
// the 16 symmetry images. Twist minimisers are precomputed per twist;
// flip/slice break ties among them (twist-only choice is not
// orbit-invariant when the twist has a nontrivial stabiliser).
static uint32_t h1Trans[2187*495*4];
static int h1TransReady = 0;
static inline int h1IndexOf(int twist, int flip, int slice) {
  if (h1TransReady) {
    const uint32_t *e = &h1Trans[(twist * 495 + slice) * 4];
    int nc = (int)((e[0] >> 24) & 0xFF);
    if (nc != 255) {
      int bestFr = flipPerm[e[0] & 15][flip] ^ (int)((e[0] >> 4) & 0x7FF);
      int bestSr = (int)((e[0] >> 15) & 0x1FF);
      for (int i = 1; i < nc; i++) {
        int fr = flipPerm[e[i] & 15][flip] ^ (int)((e[i] >> 4) & 0x7FF);
        int sr = (int)((e[i] >> 15) & 0x1FF);
        if (fr < bestFr || (fr == bestFr && sr < bestSr)) { bestFr = fr; bestSr = sr; }
      }
      return (twistClass[twist] * 2048 + bestFr) * 495 + bestSr;
    }
  }
  int nc = twistCandCount[twist];
  int s0 = twistCandSyms[twist][0];
  int bestFr = flipPerm[s0][flip] ^ flipMask[s0][slice];
  int bestSr = sliceSym[s0][slice];
  for (int i = 1; i < nc; i++) {
    int s = twistCandSyms[twist][i];
    int fr = flipPerm[s][flip] ^ flipMask[s][slice];
    int sr = sliceSym[s][slice];
    if (fr < bestFr || (fr == bestFr && sr < bestSr)) { bestFr = fr; bestSr = sr; }
  }
  return (twistClass[twist] * 2048 + bestFr) * 495 + bestSr;
}
static void buildH1Trans(void) {
  for (int t = 0; t < 2187; t++) {
    int nc = twistCandCount[t];
    for (int sl = 0; sl < 495; sl++) {
      uint32_t *e = &h1Trans[(t * 495 + sl) * 4];
      if (nc > 4) { e[0] = 255u << 24; e[1] = e[2] = e[3] = 0; continue; }
      for (int i = 0; i < 4; i++) {
        if (i < nc) { int s = twistCandSyms[t][i]; e[i] = (uint32_t)s | ((uint32_t)flipMask[s][sl] << 4) | ((uint32_t)sliceSym[s][sl] << 15) | (i == 0 ? ((uint32_t)nc << 24) : 0); }
        else e[i] = 0;
      }
    }
  }
  h1TransReady = 1;
}
static int32_t h1RadixCnt[65536];
static void h1RadixSort(int32_t *a, int32_t *aux, int n) {
  for (int i = 0; i < 65536; i++) h1RadixCnt[i] = 0;
  for (int i = 0; i < n; i++) h1RadixCnt[a[i] & 0xFFFF]++;
  int sum = 0; for (int i = 0; i < 65536; i++) { int c = h1RadixCnt[i]; h1RadixCnt[i] = sum; sum += c; }
  for (int i = 0; i < n; i++) aux[h1RadixCnt[a[i] & 0xFFFF]++] = a[i];
  for (int i = 0; i < 65536; i++) h1RadixCnt[i] = 0;
  for (int i = 0; i < n; i++) h1RadixCnt[(aux[i] >> 16) & 0xFFFF]++;
  sum = 0; for (int i = 0; i < 65536; i++) { int c = h1RadixCnt[i]; h1RadixCnt[i] = sum; sum += c; }
  for (int i = 0; i < n; i++) a[h1RadixCnt[(aux[i] >> 16) & 0xFFFF]++] = aux[i];
}
static void buildReducedTable(void) {
  if (!useReduced) return;
  int reps[2187]; int nrep = 0;
  for (int t = 0; t < 2187; t++) {
    int best = 1000000, bs = 0;
    for (int s = 0; s < NSYM; s++) { int v = twistSym[s][t]; if (v < best) { best = v; bs = s; } }
    twistSymIdx[t] = (uint8_t)bs;
    int nc = 0;
    for (int s = 0; s < NSYM; s++) if (twistSym[s][t] == best) twistCandSyms[t][nc++] = (uint8_t)s;
    twistCandCount[t] = (uint8_t)nc;
    int seen = 0; for (int i = 0; i < nrep; i++) if (reps[i] == best) seen = 1;
    if (!seen) reps[nrep++] = best;
  }
  // sort reps ascending, assign classes
  for (int i = 0; i < nrep; i++) for (int j = i + 1; j < nrep; j++) if (reps[j] < reps[i]) { int tmp = reps[i]; reps[i] = reps[j]; reps[j] = tmp; }
  NTWISTCLASS = nrep;
  for (int i = 0; i < nrep; i++) twistRepVal[i] = (uint16_t)reps[i];
  for (int t = 0; t < 2187; t++) {
    int best = twistSym[twistSymIdx[t]][t];
    int cls = 0; for (int i = 0; i < nrep; i++) if (reps[i] == best) cls = i;
    twistClass[t] = (uint8_t)cls;
  }
  for (int c = 0; c < NTWISTCLASS; c++) {
    int t = twistRepVal[c];
    for (int m = 0; m < 18; m++) {
      int t2 = twistMove[t*18+m];
      twistRepMoveC[c][m] = twistClass[t2];
      twistRepMoveT[c][m] = (uint16_t)t2;
    }
  }
  buildH1Trans();
  // verify quotient edges: reduce(move(state)) == moveRep(reduce(state)) on random states
  int bad = 0;
  rngState = 777u;
  for (int trial = 0; trial < 20000 && !bad; trial++) {
    int t = (int)(rnd32() % 2187), f = (int)(rnd32() % 2048), sl = (int)(rnd32() % 495);
    int idx = h1IndexOf(t, f, sl);
    int c = idx / (2048 * 495); int rem = idx - c * 2048 * 495; int fr = rem / 495; int sr = rem - fr * 495;
    int setA[18], setB[18];
    for (int m = 0; m < 18; m++) {
      int t2 = twistMove[t*18+m], f2 = flipMove[f*18+m], s2 = sliceMove[sl*18+m];
      setA[m] = h1IndexOf(t2, f2, s2);
      int c2 = twistRepMoveC[c][m], t2v = twistRepMoveT[c][m];
      int f2v = flipMove[fr*18+m], s2v = sliceMove[sr*18+m];
      int s0 = twistCandSyms[t2v][0];
      int fr2 = flipPerm[s0][f2v] ^ flipMask[s0][s2v];
      int sr2 = sliceSym[s0][s2v];
      for (int ci2 = 1; ci2 < twistCandCount[t2v]; ci2++) {
        int ss = twistCandSyms[t2v][ci2];
        int frc = flipPerm[ss][f2v] ^ flipMask[ss][s2v];
        int src = sliceSym[ss][s2v];
        if (frc < fr2 || (frc == fr2 && src < sr2)) { fr2 = frc; sr2 = src; }
      }
      setB[m] = (c2 * 2048 + fr2) * 495 + sr2;
    }
    for (int i = 0; i < 18; i++) for (int j = i + 1; j < 18; j++) {
      if (setA[j] < setA[i]) { int tmp = setA[i]; setA[i] = setA[j]; setA[j] = tmp; }
      if (setB[j] < setB[i]) { int tmp = setB[i]; setB[i] = setB[j]; setB[j] = tmp; }
    }
    for (int m = 0; m < 18; m++) if (setA[m] != setB[m]) {
#ifdef NATIVE_TEST
      if (!bad) {
        fprintf(stderr, "quot mismatch t=%d f=%d sl=%d idx=%d c=%d fr=%d sr=%d\n", t, f, sl, idx, c, fr, sr);
        fprintf(stderr, " setA:"); for (int i = 0; i < 18; i++) fprintf(stderr, " %d", setA[i]); fprintf(stderr, "\n");
        fprintf(stderr, " setB:"); for (int i = 0; i < 18; i++) fprintf(stderr, " %d", setB[i]); fprintf(stderr, "\n");
        // check representative orbit: sym_{s*}(x) coords vs (Trep,fr,sr), x from scramble with coords t,f,sl? Build cubie with twist t, flip f, slice sl (cp=id, ep from slice, eo from flip, co from twist)
        Cubie xc; cubieFromTwist(t, &xc);
        { Cubie sc2; cubieFromSlice(sl, &sc2); for (int i = 0; i < 12; i++) xc.ep[i] = sc2.ep[i]; int xx = f, ss2 = 0; for (int i = 10; i >= 0; i--) { xc.eo[i] = (int8_t)(xx & 1); ss2 += xc.eo[i]; xx >>= 1; } xc.eo[11] = (int8_t)(ss2 & 1); }
        int ssym = twistSymIdx[t];
        Cubie symx; symCubie(&xc, &udMats[ssym], &symx);
        fprintf(stderr, " s*=%d symx coords t=%d f=%d sl=%d expect Trep=%d fr=%d sr=%d\n", ssym, twistCoord(symx.co), flipCoord(symx.eo), sliceCoord(symx.ep), twistRepVal[c], fr, sr);
        fprintf(stderr, " xc coords t=%d f=%d sl=%d\n", twistCoord(xc.co), flipCoord(xc.eo), sliceCoord(xc.ep));
      }
#endif
      bad = 1;
    }
  }
#ifdef NATIVE_TEST
  { static clock_t _rv; fprintf(stderr, "reduced verify done bad=%d\n", bad); }
#endif
  if (bad) { useReduced = 0; return; }
#ifdef NATIVE_TEST
  { int seenT[2187] = {0}; int ncd[17] = {0}; int distinct = 0;
    for (int c = 0; c < NTWISTCLASS; c++) for (int m = 0; m < 18; m++) { int t2v = twistRepMoveT[c][m]; if (!seenT[t2v]) { seenT[t2v] = 1; distinct++; ncd[twistCandCount[t2v]]++; } }
    fprintf(stderr, "t2v distinct=%d ncdist:", distinct); for (int i = 0; i < 17; i++) if (ncd[i]) fprintf(stderr, " %d:%d", i, ncd[i]); fprintf(stderr, "\n");
    int ncdAll[17] = {0}; for (int t = 0; t < 2187; t++) ncdAll[twistCandCount[t]]++;
    fprintf(stderr, "all twists ncdist:"); for (int i = 0; i < 17; i++) if (ncdAll[i]) fprintf(stderr, " %d:%d", i, ncdAll[i]); fprintf(stderr, "\n"); }
#endif
  h1Size = NTWISTCLASS * 2048 * 495;
  for (int i = 0; i < h1Size; i++) h1dist[i] = H1_MISS;
  int goal = h1IndexOf(0, 0, SLICE_GOAL);
  h1dist[goal] = 0;
  int32_t *front = h1FA, *next = h1FB;
  int nFront = 1; front[0] = goal;
  for (int d = 0; d < H1_DEPTH; d++) {
    int nd = d + 1;
    int collect = nd < H1_DEPTH;
    if (nFront > 1) h1RadixSort(front, next, nFront);
    int nNext = 0;
    int i = 0;
    while (i < nFront) {
      int idx = front[i];
      int cf = idx / 495;
      int c = cf / 2048, f = cf - c * 2048;
      int fb = f * 18;
      int c2m[18], f2vm[18], ncM[18], pf[18][4];
      const uint32_t *trm[18];
      for (int m = 0; m < 18; m++) {
        c2m[m] = twistRepMoveC[c][m];
        f2vm[m] = flipMove[fb + m];
        int t2v = twistRepMoveT[c][m];
        trm[m] = &h1Trans[t2v * 495 * 4];
        int nc = twistCandCount[t2v];
        ncM[m] = nc > 4 ? 255 : nc;
        if (nc <= 4) for (int ci2 = 0; ci2 < nc; ci2++) pf[m][ci2] = flipPerm[twistCandSyms[t2v][ci2]][f2vm[m]];
      }
      while (i < nFront && front[i] / 495 == cf) {
        int sl = front[i] - cf * 495;
        int sb = sl * 18;
        for (int m = 0; m < 18; m++) {
          int s2 = sliceMove[sb + m];
          const uint32_t *e = &trm[m][s2 * 4];
          int nc = ncM[m];
          int fr2, sr2;
          if (nc == 255) {
            int t2v = twistRepMoveT[c][m];
            int s0 = twistCandSyms[t2v][0];
            fr2 = flipPerm[s0][f2vm[m]] ^ flipMask[s0][s2];
            sr2 = sliceSym[s0][s2];
            for (int ci2 = 1; ci2 < twistCandCount[t2v]; ci2++) {
              int ss = twistCandSyms[t2v][ci2];
              int frc = flipPerm[ss][f2vm[m]] ^ flipMask[ss][s2];
              int src = sliceSym[ss][s2];
              if (frc < fr2 || (frc == fr2 && src < sr2)) { fr2 = frc; sr2 = src; }
            }
          } else {
            fr2 = pf[m][0] ^ (int)((e[0] >> 4) & 0x7FF);
            sr2 = (int)((e[0] >> 15) & 0x1FF);
            for (int ci2 = 1; ci2 < nc; ci2++) {
              int frc = pf[m][ci2] ^ (int)((e[ci2] >> 4) & 0x7FF);
              int src = (int)((e[ci2] >> 15) & 0x1FF);
              if (frc < fr2 || (frc == fr2 && src < sr2)) { fr2 = frc; sr2 = src; }
            }
          }
          int idx2 = (c2m[m] * 2048 + fr2) * 495 + sr2;
          if (h1dist[idx2] == H1_MISS) { h1dist[idx2] = (uint8_t)nd; if (collect) next[nNext++] = idx2; }
        }
        i++;
      }
    }
#ifdef NATIVE_TEST
    fprintf(stderr, "h1 layer %d count %d\n", d, nFront);
#endif
    int32_t *tmp = front; front = next; next = tmp;
    nFront = nNext;
  }
}
static inline int h1Exact(int twist, int flip, int slice, int cheap) {
  if (!useReduced) return cheap;
  int d = h1dist[h1IndexOf(twist, flip, slice)];
  if (d == H1_MISS) return cheap > H1_DEPTH + 1 ? cheap : H1_DEPTH + 1;
  return d > cheap ? d : cheap;
}

// ---------- search state ----------
static long long nodes = 0, nodeBudget = 0;
static long long p1Entries = 0, p2Nodes = 0, hEntries = 0, p2Calls = 0;
static int8_t p1Moves[64], p2Moves[32];
static int foundLen = 0, foundEff = 0;
static int8_t curEp[12], tmpEp[12];
static int curCornerG = 0;
static int p1LastMove = -1, p1LastAxis2 = 0;

typedef struct Orient Orient;
typedef struct Cube Cube;
struct Orient {
  Cube *cube;
  int8_t ep0[12];
  int twist, flip, slice, corner, lb, lb2;
  int faceMap[6];
  int inverted;
  int bestLen, bestEst, sandEst, minDeepLB, lb12, lb13, lb14, live13, live14, bestEst13, bestEst14, sliced14;
  int deepHist[36];
  long long nodesUsed, cost13, base12, cost14;
  // resumable DFS state
  int stackTop, d1cap, done, doneCap;
  int32_t stTwist[64], stFlip[64], stSlice[64], stCorner[64];
  int8_t stEp[64*12];
  int8_t stH[64], stCd[64], stCpdb[64], stPrevFace[64], stPrevAxis2[64], stMove[64], stEntered[64], stNcand[64], stChildIdx[64];
  int8_t candMove[64*18];
  uint16_t candTwist[64*18], candFlip[64*18], candSlice[64*18], candCorner[64*18];
  int8_t candH[64*18], candKey[64*18], candCpdb[64*18], candIdx[64*18], candCnt[64*32];
};
struct Cube {
  int idx, bestLen, bestMoveLen, c13done, c14done;
  int8_t bestMoves[40];
  Orient orients[6];
  // IDA* full-cube search state (original frame)
  int idaTwist0, idaFlip0, idaSlice0, idaCorner0, idaUd0, idaLB;
  int8_t idaEp0[12];
  int idaL, idaStatus, idaStackTop; // status: 0=needs init, 1=running, 2=proven optimal
  int32_t idaStTw[24], idaStFl[24], idaStSl[24], idaStCo[24], idaStUd[24];
  int8_t idaStEp[24*12], idaStPrevFace[24], idaStPrevAxis2[24], idaStNcand[24], idaStChildIdx[24], idaStMove[24], idaStEntered[24];
  int8_t idaCandM[24*18], idaCandH[24*18];
  uint16_t idaCandTw[24*18], idaCandFl[24*18], idaCandSl[24*18], idaCandCo[24*18], idaCandUd[24*18];
  int8_t idaPath[24];
};
static Cube cubes[10];
static Orient *curOrient = 0;
static Cube *curCube = 0;

static void reconstructEp(int p1Len) {
  for (int j = 0; j < 12; j++) curEp[j] = curOrient->stEp[p1Len*12+j];
  return;
  for (int j = 0; j < 12; j++) curEp[j] = curOrient->ep0[j];
  for (int i = 0; i < p1Len; i++) {
    int be = p1Moves[i] * 12;
    for (int j = 0; j < 12; j++) tmpEp[j] = curEp[j];
    for (int j = 0; j < 12; j++) curEp[j] = tmpEp[mEp[be+j]];
  }
}
static int mergeMoves(const int8_t *list, int n, int8_t *out) {
  int len = 0;
  for (int i = 0; i < n; i++) {
    int m = list[i]; int face = m / 3;
    if (len > 0 && (out[len-1] / 3) == face) {
      int top = out[--len];
      int q = (quarters(top) + quarters(m)) & 3;
      if (q != 0) out[len++] = (int8_t)(face * 3 + (q - 1));
    } else out[len++] = (int8_t)m;
  }
  return len;
}
static void mapMovesBack(const int8_t *moves, int n, const int *faceMap, int inverted, int8_t *out) {
  for (int i = 0; i < n; i++) { int m = moves[i]; out[i] = (int8_t)(faceMap[m/3] * 3 + (m % 3)); }
  if (inverted) {
    for (int i = 0, j = n - 1; i < j; i++, j--) { int8_t t = out[i]; out[i] = out[j]; out[j] = t; }
    for (int i = 0; i < n; i++) { int m = out[i]; out[i] = (int8_t)((m/3)*3 + (2 - (m%3))); }
  }
}

// phase-2 memo: open-addressing hash, key -> (lb, exactD, moves in pool)
#define MEMO_SIZE (1<<21)
#define MEMO_MASK (MEMO_SIZE-1)
static uint64_t memoKey[MEMO_SIZE];
static int8_t memoLb[MEMO_SIZE], memoD[MEMO_SIZE], memoLen[MEMO_SIZE];
static int32_t memoOff[MEMO_SIZE];
static uint8_t memoUsed[MEMO_SIZE];
static int8_t memoPool[1<<22];
static int memoPoolLen = 0;
static void memoClear(void) {
  for (int i = 0; i < MEMO_SIZE; i++) memoUsed[i] = 0;
  memoPoolLen = 0;
}
static inline int memoFind(uint64_t key) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & MEMO_MASK);
  for (int it = 0; it < 8192; it++) {
    if (!memoUsed[idx]) return -1;
    if (memoKey[idx] == key) return idx;
    idx = (idx + 1) & MEMO_MASK;
  }
  return -1;
}
static void memoSet(uint64_t key, int lb, int d, const int8_t *moves, int mlen) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & MEMO_MASK);
  int idx0 = idx;
  for (int it = 0; it < 8192; it++) {
    if (!memoUsed[idx] || memoKey[idx] == key) break;
    idx = (idx + 1) & MEMO_MASK;
    if (it == 8191) idx = idx0; // table saturated: evict hash slot
  }
  memoUsed[idx] = 1; memoKey[idx] = key; memoLb[idx] = (int8_t)lb; memoD[idx] = (int8_t)d;
  if (d >= 0 && moves && memoPoolLen + mlen <= (int)sizeof(memoPool)) {
    memoOff[idx] = memoPoolLen; memoLen[idx] = (int8_t)mlen;
    for (int i = 0; i < mlen; i++) memoPool[memoPoolLen++] = moves[i];
  } else if (d >= 0 && moves) {
    memoD[idx] = -1; memoLen[idx] = 0;
  } else memoLen[idx] = 0;
}

// ---------- phase 2 ----------
static int8_t cand2Move[32*10], cand2Sp[32*10], cand2Cost[32*10], cand2Axis2[32*10], cand2Idx[32*10];
static uint16_t cand2Corner[32*10], cand2Ud[32*10];
static int32_t cand2Key[32*10];

static int phase2DFS(int corner, int ud, int sp, int moveIdx, int depthEff, int bound, int prevFace, int prevAxis2, int isRoot) {
  if (nodes >= nodeBudget) return -1;
  nodes++; p2Nodes++;
  if (corner == 0 && ud == 0 && sp == 0) { foundLen = moveIdx; foundEff = depthEff; return 1; }
  uint64_t stateKey = ((uint64_t)((uint64_t)corner * 40320 + ud) * 24 + sp);
  int ctx = isRoot ? 64 + (p1LastMove + 1) * 2 + (p1LastAxis2 ? 1 : 0) : (prevFace + 1) * 2 + (prevAxis2 ? 1 : 0);
  uint64_t key = stateKey * 128 + (uint64_t)ctx;
  int useMemo = moveIdx <= 3;
  int mi = useMemo ? memoFind(key) : -1;
  int lbMemo = -1;
  if (mi >= 0) {
    lbMemo = memoLb[mi];
    if (memoD[mi] >= 0) {
      if (depthEff + memoD[mi] <= bound) {
        for (int i = 0; i < memoLen[mi]; i++) p2Moves[moveIdx + i] = memoPool[memoOff[mi] + i];
        foundLen = moveIdx + memoLen[mi]; foundEff = depthEff + memoD[mi];
        return 1;
      }
      return 0;
    }
    if (depthEff + lbMemo > bound) return 0;
  }
  int hIdx = hLookup(corner, ud, sp);
  if (hIdx >= 0) {
    int distB = hDist[hIdx], firstMove = hMove[hIdx];
    int discount = 0;
    if (moveIdx == 0) {
      if (p1LastMove >= 0 && (firstMove / 3) == (p1LastMove / 3) && !cancelsM(p1LastMove, firstMove)) discount = 1;
    } else {
      int prevMove = p2Moves[moveIdx - 1];
      if ((firstMove / 3) == (prevMove / 3)) discount = cancelsM(prevMove, firstMove) ? 2 : 1;
    }
    int dEff = distB - discount;
    if (depthEff + dEff <= bound) {
      int c = corner, u = ud, s = sp, len = 0;
      while (!(c == 0 && u == 0 && s == 0)) {
        int ix = hLookup(c, u, s); int mv = hMove[ix];
        p2Moves[moveIdx + len] = (int8_t)mv; len++;
        c = cornerMove[c*18+mv]; u = udEdgeMove[u*18+mv]; s = slicePermMove[s*18+mv];
      }
      foundLen = moveIdx + len; foundEff = depthEff + dEff;
      if (!isRoot || discount > 0 || (lbMemo >= 0 && lbMemo >= dEff)) {
        if (useMemo) memoSet(key, dEff, dEff, &p2Moves[moveIdx], len);
      }
      return 1;
    }
    if (!isRoot || discount > 0 || distB == 0) {
      if (useMemo && (lbMemo < 0 || dEff > lbMemo)) memoSet(key, dEff, -1, 0, 0);
      return 0;
    }
  } else {
    int h = pCornerSP[corner*24+sp];
    int h2v = pEdgeSP[ud*24+sp]; if (h2v > h) h = h2v;
    if (P2BFS_DEPTH + 1 > h) h = P2BFS_DEPTH + 1;
    if (isRoot) { h -= 1; if (h < 0) h = 0; }
    if (depthEff + h > bound) {
      if (useMemo && (lbMemo < 0 || h > lbMemo)) memoSet(key, h, -1, 0, 0);
      return 0;
    }
  }
  int base = moveIdx * 10;
  int ncand = 0;
  int cb = corner * 18, ub = ud * 18, sb = sp * 18;
  for (int pi = 0; pi < 10; pi++) {
    int m = P2_MOVES[pi];
    int face = m / 3, axis = face % 3;
    int cost = 1, childAxis2 = 0;
    if (isRoot) {
      if (p1LastMove >= 0) {
        int pf = p1LastMove / 3;
        if (face == pf) { if (cancelsM(p1LastMove, m)) continue; cost = 0; childAxis2 = p1LastAxis2; }
        else if (axis == pf % 3) childAxis2 = 1;
      }
    } else {
      if (face == prevFace) continue;
      if (prevFace >= 0 && axis == prevFace % 3) { if (face < prevFace) continue; if (prevAxis2) continue; childAxis2 = 1; }
    }
    int ncorner = cornerMove[cb+m], nud = udEdgeMove[ub+m], nsp = slicePermMove[sb+m];
    int ch = pCornerSP[ncorner*24+nsp];
    int ch2 = pEdgeSP[nud*24+nsp]; if (ch2 > ch) ch = ch2;
    if (depthEff + cost + ch > bound) continue;
    int cIdx = hLookup(ncorner, nud, nsp);
    int chh = cIdx >= 0 ? hDist[cIdx] : P2BFS_DEPTH + 1;
    if (chh > ch) ch = chh;
    if (depthEff + cost + ch > bound) continue;
    cand2Move[base+ncand] = (int8_t)m; cand2Corner[base+ncand] = (uint16_t)ncorner; cand2Ud[base+ncand] = (uint16_t)nud; cand2Sp[base+ncand] = (int8_t)nsp;
    cand2Cost[base+ncand] = (int8_t)cost; cand2Axis2[base+ncand] = (int8_t)childAxis2;
    cand2Key[base+ncand] = (depthEff + cost + ch) * 64 + ch;
    ncand++;
  }
  for (int i = 0; i < ncand; i++) cand2Idx[base+i] = (int8_t)i;
  for (int i = 1; i < ncand; i++) {
    int v = cand2Idx[base+i], kv = cand2Key[base+v];
    int j = i - 1;
    while (j >= 0 && cand2Key[base+cand2Idx[base+j]] > kv) { cand2Idx[base+j+1] = cand2Idx[base+j]; j--; }
    cand2Idx[base+j+1] = (int8_t)v;
  }
  for (int ii = 0; ii < ncand; ii++) {
    int i = cand2Idx[base+ii];
    int m = cand2Move[base+i];
    p2Moves[moveIdx] = (int8_t)m;
    int res = phase2DFS(cand2Corner[base+i], cand2Ud[base+i], cand2Sp[base+i], moveIdx + 1, depthEff + cand2Cost[base+i], bound, m / 3, cand2Axis2[base+i] == 1, 0);
    if (res == 1) {
      if (useMemo) memoSet(key, foundEff - depthEff, foundEff - depthEff, &p2Moves[moveIdx], foundLen - moveIdx);
      return 1;
    }
    if (res == -1) return -1;
  }
  int proven = bound - depthEff + 1;
  if (useMemo && (lbMemo < 0 || proven > lbMemo)) memoSet(key, proven, -1, 0, 0);
  return 0;
}

static int cornerPDBdist(int corner, int twist);
static int edgePDBdist(int slice, int udorder);
static int idaEntryH(int twist, int flip, int slice, int corner, int udorder);
static int idaChildH(int twist, int flip, int slice, int corner, int udorder);
static int udOrderOf(const int8_t *ep);
static int slicePermOf(const int8_t *ep);
static int tryPhase2(int p1Len) {
  p2Calls++;
  reconstructEp(p1Len);
  int corner = curCornerG, ud = udEdgeCoord(curEp), sp = slicePermCoord(curEp);
  int maxEff = curCube->bestLen - 1 - p1Len;
  if (maxEff < 0) return 1;
  p1LastMove = p1Len > 0 ? p1Moves[p1Len-1] : -1;
  p1LastAxis2 = (p1Len >= 2 && ((p1Moves[p1Len-1] / 3) % 3) == ((p1Moves[p1Len-2] / 3) % 3)) ? 1 : 0;
  int lb = pCornerSP[corner*24+sp];
  int lb2v = pEdgeSP[ud*24+sp]; if (lb2v > lb) lb = lb2v;
  int hIdx = hLookup(corner, ud, sp);
  int hb = hIdx >= 0 ? hDist[hIdx] : P2BFS_DEPTH + 1;
  if (hb > lb) lb = hb;
  lb -= 1; if (lb < 0) lb = 0;
  uint64_t stateKey = ((uint64_t)((uint64_t)corner * 40320 + ud) * 24 + sp);
  uint64_t rootKey = stateKey * 128 + 64 + (uint64_t)(p1LastMove + 1) * 2 + (p1LastAxis2 ? 1 : 0);
  int est = p1Len + lb;
  if (est < curOrient->bestEst) curOrient->bestEst = est;
  int rmi = memoFind(rootKey);
  if (rmi >= 0 && memoD[rmi] >= 0 && memoD[rmi] > maxEff) return 1;
  if (rmi >= 0) { if (memoLb[rmi] > maxEff) return 1; if (memoLb[rmi] > lb) lb = memoLb[rmi]; }
  for (int bound = lb; bound <= maxEff; bound++) {
    int res = phase2DFS(corner, ud, sp, 0, 0, bound, -1, 0, 1);
    if (res == 1) {
      int8_t all[96], merged[96];
      int n = 0;
      for (int i = 0; i < p1Len; i++) all[n++] = p1Moves[i];
      for (int i = 0; i < foundLen; i++) all[n++] = p2Moves[i];
      int mlen = mergeMoves(all, n, merged);
      if (mlen < curOrient->bestLen) curOrient->bestLen = mlen;
      if (mlen < curCube->bestLen) {
        curCube->bestLen = mlen;
        mapMovesBack(merged, mlen, curOrient->faceMap, curOrient->inverted, curCube->bestMoves);
        curCube->bestMoveLen = mlen;
      }
      return 1;
    }
    if (res == -1) return 0;
  }
  return 1;
}


static uint32_t unrankPacked[40320];
static uint32_t unrankEncPacked[40320];
static uint8_t udPermTable[495][18][8];
static inline int enc8(const int8_t *p);
// ---------- excursion IDA* from H states (all-move suffix search) ----------
#define EXC_MEMO_SIZE (1<<21)
#define EXC_MEMO_MASK (EXC_MEMO_SIZE-1)
static uint64_t excMemoKey[EXC_MEMO_SIZE];
static int8_t excMemoLb[EXC_MEMO_SIZE], excMemoD[EXC_MEMO_SIZE], excMemoLen[EXC_MEMO_SIZE];
static int32_t excMemoOff[EXC_MEMO_SIZE];
static uint8_t excMemoUsed[EXC_MEMO_SIZE];
static int8_t excMemoPool[1<<22];
static int excMemoPoolLen = 0;
static void excMemoClear(void) { for (int i = 0; i < EXC_MEMO_SIZE; i++) excMemoUsed[i] = 0; excMemoPoolLen = 0; }
static inline int excMemoFind(uint64_t key) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & EXC_MEMO_MASK);
  for (int it = 0; it < 8192; it++) { if (!excMemoUsed[idx]) return -1; if (excMemoKey[idx] == key) return idx; idx = (idx + 1) & EXC_MEMO_MASK; }
  return -1;
}
static void excMemoSet(uint64_t key, int lb, int d, const int8_t *moves, int mlen) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & EXC_MEMO_MASK);
  int idx0 = idx;
  for (int it = 0; it < 8192; it++) { if (!excMemoUsed[idx] || excMemoKey[idx] == key) break; idx = (idx + 1) & EXC_MEMO_MASK; if (it == 8191) idx = idx0; }
  excMemoUsed[idx] = 1; excMemoKey[idx] = key; excMemoLb[idx] = (int8_t)lb; excMemoD[idx] = (int8_t)d;
  if (d >= 0 && moves && excMemoPoolLen + mlen <= (int)sizeof(excMemoPool)) {
    excMemoOff[idx] = excMemoPoolLen; excMemoLen[idx] = (int8_t)mlen;
    for (int i = 0; i < mlen; i++) excMemoPool[excMemoPoolLen++] = moves[i];
  } else if (d >= 0 && moves) { excMemoD[idx] = -1; excMemoLen[idx] = 0; }
  else excMemoLen[idx] = 0;
}
static int8_t excPath[16], excCurPath[16];
static int excFoundLen = -1;
static long long excNodeLimit = 0;
static int excGateCap = 99, excLbSlack = 1;
static long long excBudgetPer = 3000;
static int excursionDFS(int twist, int flip, int slice, int corner, int ud, const int8_t *ep, int depth, int bound, int prevFace, int prevAxis2) {
  if (nodes >= nodeBudget) return -1;
  if (nodes >= excNodeLimit) return -2;
  nodes++;
  if (twist == 0 && flip == 0 && slice == SLICE_GOAL && corner == 0 && ud == 0 && slicePermOf(ep) == 0) {
    excFoundLen = depth;
    for (int i = 0; i < depth; i++) excPath[i] = excCurPath[i];
    return 1;
  }
  int h = idaEntryH(twist, flip, slice, corner, ud);
  if (depth + h > bound) return 0;
  if (depth >= bound) return 0;
  int li = (prevFace + 1) * 2 + (prevAxis2 ? 1 : 0);
  int tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = corner * 18;
  uint32_t pk = unrankEncPacked[ud];
  int8_t ord[8]; for (int i = 0; i < 8; i++) ord[i] = (int8_t)((pk >> (3*i)) & 7);
  int candM[18], candH[18], candT[18], candF[18], candS[18], candC[18], candU[18];
  int ncand = 0;
  for (int mi = 0; mi < moveListLen[li]; mi++) {
    int m = moveLists[li][mi];
    int nt = twistMove[tb+m], nf = flipMove[fb+m], ns = sliceMove[sb+m], nc = cornerMove[cb+m];
    int8_t nord[8]; for (int i = 0; i < 8; i++) nord[i] = ord[udPermTable[slice][m][i]];
    int nud = enc8(nord);
    int ch = idaChildH(nt, nf, ns, nc, nud);
    if (depth + 1 + ch > bound) continue;
    int j = ncand;
    while (j > 0 && candH[j-1] > ch) { candM[j]=candM[j-1]; candH[j]=candH[j-1]; candT[j]=candT[j-1]; candF[j]=candF[j-1]; candS[j]=candS[j-1]; candC[j]=candC[j-1]; candU[j]=candU[j-1]; j--; }
    candM[j] = m; candH[j] = ch; candT[j] = nt; candF[j] = nf; candS[j] = ns; candC[j] = nc; candU[j] = nud;
    ncand++;
  }
  for (int i = 0; i < ncand; i++) {
    int m = candM[i];
    int8_t ep2[12]; for (int k = 0; k < 12; k++) ep2[k] = ep[mEp[m*12+k]];
    excCurPath[depth] = (int8_t)m;
    int childAxis2 = (prevFace >= 0 && axisOf[m] == prevFace % 3) ? 1 : 0;
    int res = excursionDFS(candT[i], candF[i], candS[i], candC[i], candU[i], ep2, depth + 1, bound, faceOf[m], childAxis2);
    if (res != 0) return res;
  }
  return 0;
}
static void applyExcSolution(int depth, const int8_t *suffix, int slen) {
  int8_t all[96], merged[96];
  int n = 0;
  for (int i = 0; i < depth; i++) all[n++] = p1Moves[i];
  for (int i = 0; i < slen; i++) all[n++] = suffix[i];
  int mlen = mergeMoves(all, n, merged);
  if (mlen < curOrient->bestLen) curOrient->bestLen = mlen;
  if (mlen < curCube->bestLen) {
    curCube->bestLen = mlen;
    mapMovesBack(merged, mlen, curOrient->faceMap, curOrient->inverted, curCube->bestMoves);
    curCube->bestMoveLen = mlen;
  }
}
static int tryExcursion(int depth) {
  if (curOrient->d1cap < excGateCap) return 1;
  int bound = curCube->bestLen - 1 - depth;
  if (bound < 0 || bound > 8) return 1;
  reconstructEp(depth);
  int corner = curCornerG;
  int ud = udOrderOf(curEp);
  int sp = slicePermOf(curEp);
  int prevFace = depth > 0 ? p1Moves[depth-1] / 3 : -1;
  int prevAxis2 = (depth >= 2 && ((p1Moves[depth-1] / 3) % 3) == ((p1Moves[depth-2] / 3) % 3)) ? 1 : 0;
  uint64_t stateKey = ((uint64_t)((uint64_t)corner * 40320 + ud) * 24 + sp);
  uint64_t key = stateKey * 128 + (uint64_t)(prevFace + 1) * 2 + (uint64_t)prevAxis2;
  int mi = excMemoFind(key);
  if (mi >= 0) {
    if (excMemoD[mi] >= 0) { if (excMemoD[mi] <= bound) applyExcSolution(depth, &excMemoPool[excMemoOff[mi]], excMemoLen[mi]); return 1; }
    if (excMemoD[mi] == -2) { if (bound <= excMemoLb[mi]) return 1; }
    else if (excMemoLb[mi] > bound) return 1;
  }
  int h0 = idaEntryH(0, 0, SLICE_GOAL, corner, ud);
  if (h0 > bound) { excMemoSet(key, h0, -1, 0, 0); return 1; }
  // phase-2 lower bound gate: excursions rarely beat the P2 distance by more than 2
  int lb2 = pCornerSP[corner*24+sp];
  int lb2b = pEdgeSP[ud*24+sp]; if (lb2b > lb2) lb2 = lb2b;
  int hIdx = hLookup(corner, ud, sp);
  int hb = hIdx >= 0 ? hDist[hIdx] : P2BFS_DEPTH + 1;
  if (hb > lb2) lb2 = hb;
  lb2 -= 1; if (lb2 < 0) lb2 = 0;
  if (lb2 > bound + excLbSlack) return 1;
  excFoundLen = -1;
  excNodeLimit = nodes + excBudgetPer;
  int res = excursionDFS(0, 0, SLICE_GOAL, corner, ud, curEp, 0, bound, prevFace, prevAxis2);
  if (res == -1) return 0;
  if (res == -2) { excMemoSet(key, bound, -2, 0, 0); return 1; }
  if (res == 1) { excMemoSet(key, excFoundLen, excFoundLen, excPath, excFoundLen); applyExcSolution(depth, excPath, excFoundLen); }
  else excMemoSet(key, bound + 1, -1, 0, 0);
  return 1;
}


static int udRankOf(const int8_t *ep) {
  int8_t ord[8]; int k = 0;
  for (int i = 0; i < 12; i++) if (ep[i] < 8) ord[k++] = ep[i];
  return rank8(ord);
}
static uint16_t cornerSymT[40320][16];
static int udSymImage(int s, int slice, int uo);
static void buildSandFrontier(void);
// ---------- G1-sandwich: targets within 9 moves of solved + phase-2 Dijkstra ----------
static int useSandwich = 0;
#define SAND_TSIZE (1<<21)
#define SAND_TMASK (SAND_TSIZE-1)
static uint64_t sandTKey[SAND_TSIZE];
static int32_t sandTOff[SAND_TSIZE];
static int8_t sandTD1[SAND_TSIZE], sandTLen[SAND_TSIZE];
static uint8_t sandTUsed[SAND_TSIZE];
static int8_t sandTPool[1<<24];
static int sandTPoolLen = 0;
static int sandTargetCount = 0;
static inline uint64_t sandStateKey(int corner, int ud, int sp) { return ((uint64_t)((uint64_t)corner * 40320 + ud) * 24 + sp); }
static inline int sandTFind(uint64_t key) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_TMASK);
  for (int it = 0; it < 8192; it++) { if (!sandTUsed[idx]) return -1; if (sandTKey[idx] == key) return idx; idx = (idx + 1) & SAND_TMASK; }
  return -1;
}
static void sandTInsert(uint64_t key, int d1, const int8_t *moves, int mlen) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_TMASK);
  int idx0 = idx;
  for (int it = 0; it < 8192; it++) {
    if (!sandTUsed[idx]) break;
    if (sandTKey[idx] == key) { if (sandTD1[idx] <= d1) return; break; }
    idx = (idx + 1) & SAND_TMASK;
    if (it == 8191) idx = idx0;
  }
  if (sandTPoolLen + mlen > (int)sizeof(sandTPool)) return;
  if (!sandTUsed[idx] || sandTKey[idx] != key) sandTargetCount++;
  sandTUsed[idx] = 1; sandTKey[idx] = key; sandTD1[idx] = (int8_t)d1;
  sandTOff[idx] = sandTPoolLen; sandTLen[idx] = (int8_t)mlen;
  for (int i = 0; i < mlen; i++) sandTPool[sandTPoolLen++] = moves[i];
}
static int8_t sandEp[12];
static int8_t sandPath[12];
static long long sandDfsNodes = 0;
static void sandTargetDFS(int twist, int flip, int slice, int corner, int depth, int prevFace, int prevAxis2) {
  sandDfsNodes++;
  if (twist == 0 && flip == 0 && slice == SLICE_GOAL && depth > 0) {
    int ud = udRankOf(sandEp), sp = slicePermOf(sandEp);
    sandTInsert(sandStateKey(corner, ud, sp), depth, sandPath, depth);
  }
  if (depth >= 7) return;
  int cheap = pTwistSlice[twist*495+slice];
  int v = pFlipSlice[flip*495+slice]; if (v > cheap) cheap = v;
  v = pTwistFlip[twist*2048+flip]; if (v > cheap) cheap = v;
  if (depth + h1Exact(twist, flip, slice, cheap) > 7) return;
  int li = (prevFace + 1) * 2 + (prevAxis2 ? 1 : 0);
  int tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = corner * 18;
  for (int mi = 0; mi < moveListLen[li]; mi++) {
    int m = moveLists[li][mi];
    int nt = twistMove[tb+m], nf = flipMove[fb+m], ns = sliceMove[sb+m], nc = cornerMove[cb+m];
    int ncheap = pTwistSlice[nt*495+ns];
    int v2 = pFlipSlice[nf*495+ns]; if (v2 > ncheap) ncheap = v2;
    v2 = pTwistFlip[nt*2048+nf]; if (v2 > ncheap) ncheap = v2;
    if (depth + 1 + ncheap > 7) continue;
    int8_t saved[12];
    for (int i = 0; i < 12; i++) saved[i] = sandEp[i];
    for (int i = 0; i < 12; i++) sandEp[i] = saved[mEp[m*12+i]];
    sandPath[depth] = (int8_t)m;
    int childAxis2 = (prevFace >= 0 && axisOf[m] == prevFace % 3) ? 1 : 0;
    sandTargetDFS(nt, nf, ns, nc, depth + 1, faceOf[m], childAxis2);
    for (int i = 0; i < 12; i++) sandEp[i] = saved[i];
  }
}
static uint8_t projCS[40320*24];
static uint8_t projUS[40320*24];
#define SAND_FSIZE (1<<21)
#define SAND_FMASK (SAND_FSIZE-1)
static uint64_t sandFKey[SAND_FSIZE];
static int8_t sandFCost[SAND_FSIZE], sandFMove[SAND_FSIZE], sandFSrcD1[SAND_FSIZE];
static uint8_t sandFUsed[SAND_FSIZE];
static int sandFrontierSaturated = 0;
static int sandFrontierCount = 0;
static inline int sandFFind(uint64_t key) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_FMASK);
  for (int it = 0; it < 8192; it++) { if (!sandFUsed[idx]) return -1; if (sandFKey[idx] == key) return idx; idx = (idx + 1) & SAND_FMASK; }
  return -1;
}
static void sandFInsert(uint64_t key, int cost, int mv, int srcD1) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_FMASK);
  int idx0 = idx;
  for (int it = 0; it < 8192; it++) {
    if (!sandFUsed[idx]) break;
    if (sandFKey[idx] == key) { if (sandFCost[idx] <= cost) return; break; }
    idx = (idx + 1) & SAND_FMASK;
    if (it == 8191) { idx = idx0; sandFrontierSaturated = 1; }
  }
  if (!sandFUsed[idx] || sandFKey[idx] != key) sandFrontierCount++;
  sandFUsed[idx] = 1; sandFKey[idx] = key; sandFCost[idx] = (int8_t)cost; sandFMove[idx] = (int8_t)mv; sandFSrcD1[idx] = (int8_t)srcD1;
}
static void buildSandwich(void) {
  for (int i = 0; i < 12; i++) sandEp[i] = (int8_t)i;
  sandTInsert(sandStateKey(0, 0, 0), 0, sandPath, 0);
  sandTargetDFS(0, 0, SLICE_GOAL, 0, 0, -1, 0);
  if (sandTargetCount < 100) { useSandwich = 0; return; }
  // projection tables (multi-source Dial BFS)
  for (int i = 0; i < 40320*24; i++) { projCS[i] = 255; projUS[i] = 255; }
  for (int idx = 0; idx < SAND_TSIZE; idx++) if (sandTUsed[idx]) {
    uint64_t key = sandTKey[idx];
    int sp = (int)(key % 24); uint64_t t = key / 24;
    int ud = (int)(t % 40320); int corner = (int)(t / 40320);
    int d1 = sandTD1[idx];
    if (d1 < projCS[corner*24+sp]) projCS[corner*24+sp] = (uint8_t)d1;
    if (d1 < projUS[ud*24+sp]) projUS[ud*24+sp] = (uint8_t)d1;
  }
  for (int c = 0; c < 20; c++) {
    int any = 0;
    for (int corner = 0; corner < 40320; corner++) {
      int cb = corner * 18;
      for (int sp = 0; sp < 24; sp++) {
        if (projCS[corner*24+sp] != c) continue;
        int sb = sp * 18;
        for (int pi = 0; pi < 10; pi++) {
          int m = P2_MOVES[pi];
          int nidx = cornerMove[cb+m]*24 + slicePermMove[sb+m];
          if (projCS[nidx] > c + 1) { projCS[nidx] = (uint8_t)(c + 1); any = 1; }
        }
      }
    }
    if (!any) break;
  }
  for (int c = 0; c < 20; c++) {
    int any = 0;
    for (int ud = 0; ud < 40320; ud++) {
      int ub = ud * 18;
      for (int sp = 0; sp < 24; sp++) {
        if (projUS[ud*24+sp] != c) continue;
        int sb = sp * 18;
        for (int pi = 0; pi < 10; pi++) {
          int m = P2_MOVES[pi];
          int nidx = udEdgeMove[ub+m]*24 + slicePermMove[sb+m];
          if (projUS[nidx] > c + 1) { projUS[nidx] = (uint8_t)(c + 1); any = 1; }
        }
      }
    }
    if (!any) break;
  }
  useSandwich = 1;
#ifdef NATIVE_TEST
  fprintf(stderr, "sandwich targets=%d dfsNodes=%lld\n", sandTargetCount, sandDfsNodes);
#endif
  // frontier BFS disabled: quotient state count exceeds hash budget; IDA* sandwich used instead
}

// ---------- sandwich frontier: exact dist2 via symmetry-quotient P2 BFS ----------
static int useSandFrontier = 0;
static int8_t spSym[16][24];
static int8_t moveSym[16][18];
static int symInvIdx[16];
static void buildSandSymTables(void) {
  // spSym via cubie representatives
  for (int s = 0; s < NSYM; s++) {
    for (int sp = 0; sp < 24; sp++) {
      Cubie c = IDc;
      int8_t perm[4];
      int r = sp, mask = 0xF;
      for (int i = 0; i < 4; i++) { int f = FACT[3-i]; int idx = r / f; r -= idx * f; int v = 0; for (;;) { if (mask & (1 << v)) { if (idx == 0) break; idx--; } v++; } perm[i] = (int8_t)v; mask &= ~(1 << v); }
      for (int i = 0; i < 4; i++) c.ep[8+i] = (int8_t)(8 + perm[i]);
      Cubie sc; symCubie(&c, &udMats[s], &sc);
      spSym[s][sp] = (int8_t)slicePermCoord(sc.ep);
    }
    for (int m = 0; m < 18; m++) {
      Cubie sc; symCubie(&MOVES[m], &udMats[s], &sc);
      int found = -1;
      for (int m2 = 0; m2 < 18; m2++) {
        int eq = 1;
        for (int i = 0; i < 8; i++) if (sc.cp[i] != MOVES[m2].cp[i] || sc.co[i] != MOVES[m2].co[i]) eq = 0;
        for (int i = 0; i < 12; i++) if (sc.ep[i] != MOVES[m2].ep[i] || sc.eo[i] != MOVES[m2].eo[i]) eq = 0;
        if (eq) { found = m2; break; }
      }
      moveSym[s][m] = (int8_t)found;
    }
  }
  for (int s = 0; s < NSYM; s++) {
    symInvIdx[s] = 0;
    for (int s2 = 0; s2 < NSYM; s2++) {
      int ok = 1;
      for (int m = 0; m < 18; m++) if (moveSym[s2][moveSym[s][m]] != m) ok = 0;
      if (ok) { symInvIdx[s] = s2; break; }
    }
  }
}
static uint64_t canonP2Key(int corner, int ud, int sp, int *symOut) {
  int bc = cornerSymT[corner][0], bu = udSymImage(0, SLICE_GOAL, ud), bs = spSym[0][sp], bsy = 0;
  for (int s = 1; s < NSYM; s++) {
    int c2 = cornerSymT[corner][s];
    if (c2 > bc) continue;
    int u2 = udSymImage(s, SLICE_GOAL, ud);
    if (c2 == bc && u2 > bu) continue;
    int s2 = spSym[s][sp];
    if (c2 == bc && u2 == bu && s2 >= bs) continue;
    bc = c2; bu = u2; bs = s2; bsy = s;
  }
  if (symOut) *symOut = bsy;
  return sandStateKey(bc, bu, bs);
}
#define SAND_QSIZE (1<<23)
#define SAND_QMASK (SAND_QSIZE-1)
static uint64_t sandQKey[SAND_QSIZE];
static int8_t sandQCost[SAND_QSIZE], sandQMove[SAND_QSIZE];
static uint8_t sandQUsed[SAND_QSIZE];
static int sandQCount = 0;
static inline int sandQFind(uint64_t key) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_QMASK);
  for (int it = 0; it < 8192; it++) { if (!sandQUsed[idx]) return -1; if (sandQKey[idx] == key) return idx; idx = (idx + 1) & SAND_QMASK; }
  return -1;
}
static int sandQInsert(uint64_t key, int cost, int mv) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_QMASK);
  for (int it = 0; it < 8192; it++) {
    if (!sandQUsed[idx]) break;
    if (sandQKey[idx] == key) { if (sandQCost[idx] <= cost) return 0; break; }
    idx = (idx + 1) & SAND_QMASK;
    if (it == 8191) return -1; // saturated: caller disables frontier exactness
  }
  if (!sandQUsed[idx] || sandQKey[idx] != key) sandQCount++;
  sandQUsed[idx] = 1; sandQKey[idx] = key; sandQCost[idx] = (int8_t)cost; sandQMove[idx] = (int8_t)mv;
  return 1;
}
static void buildSandFrontier(void) {
  if (!useSandwich) return;
  buildSandSymTables();
  // sources: canonical targets with cost d1'
  for (int idx = 0; idx < SAND_TSIZE; idx++) if (sandTUsed[idx]) {
    uint64_t key = sandTKey[idx];
    int sp = (int)(key % 24); uint64_t t = key / 24;
    int ud = (int)(t % 40320); int corner = (int)(t / 40320);
    if (sandQInsert(canonP2Key(corner, ud, sp, 0), sandTD1[idx], -1) < 0) {
#ifdef NATIVE_TEST
      fprintf(stderr, "sandwich frontier saturated at sources count=%d\n", sandQCount);
#endif
      return;
    }
  }
  for (int c = 0; c <= 13; c++) {
    for (int idx = 0; idx < SAND_QSIZE; idx++) {
      if (!sandQUsed[idx] || sandQCost[idx] != c) continue;
      uint64_t key = sandQKey[idx];
      int sp = (int)(key % 24); uint64_t t = key / 24;
      int ud = (int)(t % 40320); int corner = (int)(t / 40320);
      int cb = corner * 18, ub = ud * 18, sb = sp * 18;
      for (int pi = 0; pi < 10; pi++) {
        int m = P2_MOVES[pi];
        uint64_t nkey = canonP2Key(cornerMove[cb+m], udEdgeMove[ub+m], slicePermMove[sb+m], 0);
        if (sandQInsert(nkey, c + 1, invMove(m)) < 0) {
#ifdef NATIVE_TEST
          fprintf(stderr, "sandwich frontier saturated at layer %d count=%d\n", c, sandQCount);
#endif
          return;
        }
      }
    }
  }
  useSandFrontier = 1;
#ifdef NATIVE_TEST
  fprintf(stderr, "sandwich frontier states=%d\n", sandQCount);
#endif
}
// reconstruct sandwich suffix from H state via frontier; returns suffix len or -1
static int sandFrontierSuffix2(int corner, int ud, int sp, int bound, int8_t *out) {
  int sym = 0;
  uint64_t ckey = canonP2Key(corner, ud, sp, &sym);
  int qi = sandQFind(ckey);
  if (qi < 0) return -1;
  int cost = sandQCost[qi];
  if (cost > bound) return -2; // exact dist2 exceeds bound
  int n = 0;
  int c = corner, u = ud, s = sp;
  int remaining = cost;
  for (int step = 0; step < 16; step++) {
    int ti = sandTFind(sandStateKey(c, u, s));
    if (ti >= 0 && sandTD1[ti] == remaining) {
      int len = sandTLen[ti];
      for (int i = len - 1; i >= 0; i--) out[n++] = (int8_t)invMove(sandTPool[sandTOff[ti] + i]);
      return n;
    }
    int sy = 0;
    uint64_t ck = canonP2Key(c, u, s, &sy);
    int q2 = sandQFind(ck);
    if (q2 < 0 || sandQCost[q2] != remaining) return -1;
    int mcanon = sandQMove[q2];
    if (mcanon < 0) return -1;
    int m = moveSym[symInvIdx[sy]][mcanon];
    out[n++] = (int8_t)m;
    c = cornerMove[c*18+m]; u = udEdgeMove[u*18+m]; s = slicePermMove[s*18+m];
    remaining--;
  }
  return -1;
}

// sandwich memo
#define SAND_MSIZE (1<<21)
#define SAND_MMASK (SAND_MSIZE-1)
static uint64_t sandMKey[SAND_MSIZE];
static int32_t sandMOff[SAND_MSIZE];
static int8_t sandMLb[SAND_MSIZE], sandMD[SAND_MSIZE], sandMLen[SAND_MSIZE];
static uint8_t sandMUsed[SAND_MSIZE];
static int8_t sandMPool[1<<23];
static int sandMPoolLen = 0;
static void sandMemoClear(void) { for (int i = 0; i < SAND_MSIZE; i++) sandMUsed[i] = 0; sandMPoolLen = 0; }
static inline int sandMFind(uint64_t key) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_MMASK);
  for (int it = 0; it < 8192; it++) { if (!sandMUsed[idx]) return -1; if (sandMKey[idx] == key) return idx; idx = (idx + 1) & SAND_MMASK; }
  return -1;
}
static void sandMSet(uint64_t key, int lb, int d, const int8_t *moves, int mlen) {
  uint32_t x = (uint32_t)(key * 2654435761u) ^ (uint32_t)(key >> 32);
  int idx = (int)(x & SAND_MMASK);
  int idx0 = idx;
  for (int it = 0; it < 8192; it++) { if (!sandMUsed[idx] || sandMKey[idx] == key) break; idx = (idx + 1) & SAND_MMASK; if (it == 8191) idx = idx0; }
  sandMUsed[idx] = 1; sandMKey[idx] = key; sandMLb[idx] = (int8_t)lb; sandMD[idx] = (int8_t)d;
  if (d >= 0 && moves && sandMPoolLen + mlen <= (int)sizeof(sandMPool)) {
    sandMOff[idx] = sandMPoolLen; sandMLen[idx] = (int8_t)mlen;
    for (int i = 0; i < mlen; i++) sandMPool[sandMPoolLen++] = moves[i];
  } else if (d >= 0 && moves) { sandMD[idx] = -1; sandMLen[idx] = 0; }
  else sandMLen[idx] = 0;
}
static int8_t sandCurPath[16], sandFoundSuffix[40];
static int sandFoundLen = -1;
static long long sandNodeLimit = 0;
static long long sandCalls = 0, sandFinds = 0, sandApplied = 0, sandSearchNodes = 0;

// reconstruct suffix from frontier state; returns suffix length appended to out (P2 path + B), or -1 on broken chain
static int sandFrontierSuffix(int corner, int ud, int sp, int8_t *out) {
  int n = 0;
  int c = corner, u = ud, s = sp;
  for (int step = 0; step < 14; step++) {
    int ti = sandTFind(sandStateKey(c, u, s));
    int fi = sandFFind(sandStateKey(c, u, s));
    if (fi < 0) return -1;
    if (ti >= 0 && sandTD1[ti] == sandFCost[fi]) {
      int len = sandTLen[ti];
      for (int i = len - 1; i >= 0; i--) out[n++] = (int8_t)invMove(sandTPool[sandTOff[ti] + i]);
      return n;
    }
    int mv = sandFMove[fi];
    if (mv < 0) return -1;
    out[n++] = (int8_t)mv;
    c = cornerMove[c*18+mv]; u = udEdgeMove[u*18+mv]; s = slicePermMove[s*18+mv];
  }
  return -1;
}
static int sandBound = 0, sandBestLen = 0, sandDepth0 = 0;
static int8_t sandBestSuffix[40];
static int sandDFS(int corner, int ud, int sp, int depth, int prevFace, int prevAxis2, int isRoot) {
  if (nodes >= nodeBudget) return -1;
  if (nodes >= sandNodeLimit) return -2;
  nodes++;
  int ti = sandTFind(sandStateKey(corner, ud, sp));
  if (ti >= 0) {
    int L = depth + sandTD1[ti];
    if (L <= sandBound && L < sandBestLen) {
      sandBestLen = L;
      for (int i = 0; i < depth; i++) sandBestSuffix[i] = sandCurPath[i];
      int len = sandTLen[ti];
      for (int i = len - 1; i >= 0; i--) sandBestSuffix[depth + (len - 1 - i)] = (int8_t)invMove(sandTPool[sandTOff[ti] + i]);
      int bl = curCube->bestLen;
      applyExcSolution(sandDepth0, sandBestSuffix, L);
      if (curCube->bestLen < bl) sandBound = curCube->bestLen - 1 - sandDepth0 + 2;
    }
  }
  int lb = projCS[corner*24+sp];
  int lb2v = projUS[ud*24+sp]; if (lb2v > lb) lb = lb2v;
  if (depth + lb > sandBound) return 0;
  if (depth >= sandBound) return 0;
  int candM[10], candH[10], candC[10], candU[10], candS[10], candA2[10];
  int ncand = 0;
  int cb = corner * 18, ub = ud * 18, sb = sp * 18;
  for (int pi = 0; pi < 10; pi++) {
    int m = P2_MOVES[pi];
    int face = m / 3, axis = face % 3;
    int childAxis2 = 0;
    if (isRoot) {
      if (p1LastMove >= 0) {
        int pf = p1LastMove / 3;
        if (face == pf) { if (cancelsM(p1LastMove, m)) continue; childAxis2 = p1LastAxis2; }
        else if (axis == pf % 3) childAxis2 = 1;
      }
    } else {
      if (face == prevFace) continue;
      if (prevFace >= 0 && axis == prevFace % 3) { if (face < prevFace) continue; if (prevAxis2) continue; childAxis2 = 1; }
    }
    int nc = cornerMove[cb+m], nu = udEdgeMove[ub+m], ns = slicePermMove[sb+m];
    int ch = projCS[nc*24+ns];
    int ch2 = projUS[nu*24+ns]; if (ch2 > ch) ch = ch2;
    if (depth + 1 + ch > sandBound) continue;
    int j = ncand;
    while (j > 0 && candH[j-1] > ch) { candM[j]=candM[j-1]; candH[j]=candH[j-1]; candC[j]=candC[j-1]; candU[j]=candU[j-1]; candS[j]=candS[j-1]; candA2[j]=candA2[j-1]; j--; }
    candM[j] = m; candH[j] = ch; candC[j] = nc; candU[j] = nu; candS[j] = ns; candA2[j] = childAxis2;
    ncand++;
  }
  for (int i = 0; i < ncand; i++) {
    sandCurPath[depth] = (int8_t)candM[i];
    int res = sandDFS(candC[i], candU[i], candS[i], depth + 1, candM[i] / 3, candA2[i], 0);
    if (res != 0) return res;
  }
  return 0;
}
static int trySandwich(int depth) {
  if (!useSandwich) return 1;
  sandCalls++;
  if (curOrient->d1cap < 12) return 1;
  if (depth < curOrient->d1cap - 1) return 1;
  int bound = curCube->bestLen - 1 - depth + 2;
  if (bound < 0 || bound > 12) return 1;
  reconstructEp(depth);
  int corner = curCornerG;
  int ud = udRankOf(curEp);
  int sp = slicePermOf(curEp);
  int lb = projCS[corner*24+sp];
  int lb2v = projUS[ud*24+sp]; if (lb2v > lb) lb = lb2v;
  int est = depth + lb - 2; if (est < 0) est = 0;
#ifndef SAND_EST_OFF
  if (est < curOrient->bestEst) curOrient->bestEst = est;
  if (est < curOrient->sandEst) curOrient->sandEst = est;
#endif
  return 1; // sandwich search disabled: est-only (search applied=0 on all gate sets)
  p1LastMove = depth > 0 ? p1Moves[depth-1] : -1;
  p1LastAxis2 = (depth >= 2 && ((p1Moves[depth-1] / 3) % 3) == ((p1Moves[depth-2] / 3) % 3)) ? 1 : 0;
  uint64_t stateKey = sandStateKey(corner, ud, sp);
  uint64_t key = stateKey * 128 + (uint64_t)(p1LastMove + 1) * 2 + (uint64_t)p1LastAxis2;
  if (useSandFrontier) {
    int8_t suffix[40];
    int sl = sandFrontierSuffix2(corner, ud, sp, bound, suffix);
    if (sl >= 0) { sandFinds++; int _bl = curCube->bestLen; applyExcSolution(depth, suffix, sl); if (curCube->bestLen < _bl) sandApplied++; return 1; }
    if (sl == -2) return 1; // dist2 > bound proven
    // frontier miss: dist2 > 13; fall through to IDA* only if bound > 13
    if (bound <= 13) return 1;
  }
  int mi = sandMFind(key);
  if (mi >= 0) {
    if (sandMD[mi] >= 0 && sandMD[mi] <= bound) { applyExcSolution(depth, &sandMPool[sandMOff[mi]], sandMLen[mi]); return 1; }
    if (sandMD[mi] == -2) { if (bound <= sandMLb[mi]) return 1; }
    else if (sandMD[mi] < 0 && sandMLb[mi] > bound) return 1;
  }
  if (lb > bound) { sandMSet(key, lb, -1, 0, 0); return 1; }
  sandBound = bound; sandBestLen = bound + 1; sandDepth0 = depth;
  sandNodeLimit = nodes + 6000;
  long long _sn0 = nodes;
  int _bl0 = curCube->bestLen;
  int res = sandDFS(corner, ud, sp, 0, -1, 0, 1);
  sandSearchNodes += nodes - _sn0;
  if (curCube->bestLen < _bl0) { sandFinds++; sandApplied++; }
  if (res == -1) return 0;
  if (res == -2) {
    if (sandBestLen <= bound) sandMSet(key, sandBestLen, sandBestLen, sandBestSuffix, sandBestLen);
    else sandMSet(key, bound, -2, 0, 0);
    return 1;
  }
  if (sandBestLen <= bound) sandMSet(key, sandBestLen, sandBestLen, sandBestSuffix, sandBestLen);
  else sandMSet(key, bound + 1, -1, 0, 0);
  return 1;
}

// ---------- phase 1: resumable DFS ----------
static long long runOrientationInner(Orient *orient, long long budget) {
  nodes = 0; nodeBudget = budget;
  curCube = orient->cube; curOrient = orient;
  if (orient->done) return 0;
  if (orient->stackTop < 0) {
    orient->d1cap = orient->doneCap + 1 > orient->lb ? orient->doneCap + 1 : orient->lb;
    orient->stackTop = 0;
    orient->stTwist[0] = orient->twist; orient->stFlip[0] = orient->flip; orient->stSlice[0] = orient->slice; orient->stCorner[0] = orient->corner;
    orient->stH[0] = (int8_t)orient->lb; orient->stCd[0] = (int8_t)cornerDist[orient->corner]; orient->stCpdb[0] = (int8_t)cornerPDBdist(orient->corner, orient->twist); orient->stCpdb[0] = (int8_t)cornerPDBdist(orient->corner, orient->twist);
    orient->stPrevFace[0] = -1; orient->stPrevAxis2[0] = 0; orient->stEntered[0] = 0;
    for (int i = 0; i < 12; i++) orient->stEp[i] = orient->ep0[i];
    orient->minDeepLB = 99; for (int q = 0; q < 36; q++) orient->deepHist[q] = 0;
  }
  int d1cap = orient->d1cap;
  int bestLen = curCube->bestLen;
  int stackTop = orient->stackTop;
  while (stackTop >= 0 && nodes < nodeBudget) {
    int depth = stackTop;
    if (!orient->stEntered[depth]) {
      if (nodes >= nodeBudget) break;
      nodes++; p1Entries++;
      int twist = orient->stTwist[depth], flip = orient->stFlip[depth], slice = orient->stSlice[depth], corner = orient->stCorner[depth];
      int cheap = orient->stH[depth];
      if (depth + cheap > d1cap || depth + orient->stCd[depth] >= bestLen) { stackTop--; continue; }
      int fullH = h1Exact(twist, flip, slice, cheap);
      if (depth + fullH > d1cap) { stackTop--; continue; }
      if (depth + orient->stCpdb[depth] >= bestLen) { stackTop--; continue; }
      if (depth >= 8 && depth + edgePDBdist(slice, udOrderOf(&orient->stEp[depth*12])) >= bestLen) { stackTop--; continue; }
      orient->stEntered[depth] = 1;
      if (twist == 0 && flip == 0 && slice == SLICE_GOAL) {
        hEntries++;
        curCornerG = corner;
        for (int i = 1; i <= depth; i++) p1Moves[i-1] = orient->stMove[i];
        orient->stackTop = stackTop;
        int ok = 1;
        if (depth == d1cap) ok = tryPhase2(depth);
        if (ok) ok = trySandwich(depth);
        if (ok) ok = tryExcursion(depth);
        stackTop = orient->stackTop;
        bestLen = curCube->bestLen;
        if (!ok) { orient->stEntered[depth] = 0; break; }
      }
      if (depth == d1cap) { stackTop--; continue; }
      int base = depth * 18;
      int ncand = 0;
      int tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = corner * 18;
      int prevFace = orient->stPrevFace[depth], prevAxis2 = orient->stPrevAxis2[depth] == 1;
      int bl = bestLen;
      int li = (prevFace + 1) * 2 + (prevAxis2 ? 1 : 0);
      int nd1 = depth + 1;
      for (int mi = 0; mi < moveListLen[li]; mi++) {
        int m = moveLists[li][mi];
        int nt = twistMove[tb+m], nf = flipMove[fb+m], ns = sliceMove[sb+m];
        int h1 = pTwistSlice[nt*495+ns], h2 = pFlipSlice[nf*495+ns], h3 = pTwistFlip[nt*2048+nf];
        int nh = h1 > h2 ? h1 : h2; if (h3 > nh) nh = h3;
        int nc = cornerMove[cb+m];
        int cd = cornerDist[nc];
        int cpdb = cornerPDBdist(nc, nt);
        if (nd1 >= d1cap - 1) {
          int lbv = nh > cd ? nh : cd; if (cpdb > lbv) lbv = cpdb;
          int tot = nd1 + lbv;
          if (tot < bl) {
            int8_t ep2[12];
            for (int i2 = 0; i2 < 12; i2++) ep2[i2] = orient->stEp[depth*12 + mEp[m*12+i2]];
            int epdb = edgePDBdist(ns, udOrderOf(ep2));
            if (epdb > lbv) lbv = epdb;
            if (nt == 0 && nf == 0 && ns == SLICE_GOAL) {
              int sp2 = slicePermOf(ep2);
              int ud2 = udRankOf(ep2);
              int plb = pCornerSP[nc*24+sp2];
              int plb2 = pEdgeSP[ud2*24+sp2]; if (plb2 > plb) plb = plb2;
              int hi2 = hLookup(nc, ud2, sp2);
              int hb2 = hi2 >= 0 ? hDist[hi2] : P2BFS_DEPTH + 1;
              if (hb2 > plb) plb = hb2;
              plb -= 1; if (plb < 0) plb = 0;
              if (plb > lbv) lbv = plb;
            }
            tot = nd1 + lbv;
          }
          if (tot < orient->minDeepLB) orient->minDeepLB = tot;
          orient->deepHist[tot < 35 ? tot : 35]++;
        }
        if (nd1 + nh > d1cap) continue;
        if (nd1 + cd >= bl) continue;
        if (nd1 + cpdb >= bl) continue;
        orient->candMove[base+ncand] = (int8_t)m; orient->candTwist[base+ncand] = (uint16_t)nt; orient->candFlip[base+ncand] = (uint16_t)nf; orient->candSlice[base+ncand] = (uint16_t)ns; orient->candCorner[base+ncand] = (uint16_t)nc;
        orient->candH[base+ncand] = (int8_t)nh; orient->candKey[base+ncand] = (int8_t)cd; orient->candCpdb[base+ncand] = (int8_t)cpdb;
        ncand++;
      }
      int cntBase = depth * 32;
      for (int i = 0; i < 16; i++) orient->candCnt[cntBase+i] = 0;
      for (int i = 0; i < ncand; i++) orient->candCnt[cntBase + orient->candH[base+i]]++;
      int off = 0;
      for (int i = 0; i < 16; i++) { int c = orient->candCnt[cntBase+i]; orient->candCnt[cntBase+i] = (int8_t)off; off += c; }
      for (int i = 0; i < ncand; i++) orient->candIdx[base + orient->candCnt[cntBase + orient->candH[base+i]]++] = (int8_t)i;
      int bstart = 0;
      while (bstart < ncand) {
        int bend = bstart + 1;
        int kv = orient->candH[base + orient->candIdx[base+bstart]];
        while (bend < ncand && orient->candH[base + orient->candIdx[base+bend]] == kv) bend++;
        for (int i = bstart + 1; i < bend; i++) {
          int v = orient->candIdx[base+i], vv = orient->candKey[base+v];
          int j = i - 1;
          while (j >= bstart && orient->candKey[base + orient->candIdx[base+j]] > vv) { orient->candIdx[base+j+1] = orient->candIdx[base+j]; j--; }
          orient->candIdx[base+j+1] = (int8_t)v;
        }
        bstart = bend;
      }
      orient->stNcand[depth] = (int8_t)ncand; orient->stChildIdx[depth] = 0;
    }
    if (orient->stChildIdx[depth] < orient->stNcand[depth]) {
      int base = depth * 18;
      int i = orient->candIdx[base + orient->stChildIdx[depth]++];
      int m = orient->candMove[base+i];
      p1Moves[depth] = (int8_t)m;
      int nd = depth + 1;
      orient->stMove[nd] = (int8_t)m;
      orient->stTwist[nd] = orient->candTwist[base+i]; orient->stFlip[nd] = orient->candFlip[base+i]; orient->stSlice[nd] = orient->candSlice[base+i]; orient->stCorner[nd] = orient->candCorner[base+i];
      orient->stH[nd] = orient->candH[base+i]; orient->stCd[nd] = orient->candKey[base+i]; orient->stCpdb[nd] = orient->candCpdb[base+i]; orient->stPrevFace[nd] = faceOf[m];
      orient->stPrevAxis2[nd] = (orient->stPrevFace[depth] >= 0 && axisOf[m] == orient->stPrevFace[depth] % 3) ? 1 : 0;
      for (int i = 0; i < 12; i++) orient->stEp[nd*12+i] = orient->stEp[depth*12 + mEp[m*12+i]];
      orient->stEntered[nd] = 0;
      stackTop = nd;
    } else {
      stackTop--;
    }
  }
  orient->stackTop = stackTop;
  if (stackTop < 0) { orient->doneCap = d1cap;
    if (d1cap == 12) orient->lb12 = orient->minDeepLB;
    if (d1cap == 13 || d1cap == 14) { int live = 0; for (int q = 0; q < curCube->bestLen && q < 36; q++) live += orient->deepHist[q]; if (d1cap == 13) { orient->lb13 = orient->minDeepLB; orient->live13 = live; orient->bestEst13 = orient->bestEst; } else { orient->lb14 = orient->minDeepLB; orient->live14 = live; orient->bestEst14 = orient->bestEst; } }
  }
  return nodes;
}
static long long runToCap(Orient *orient, int target, long long budget) {
  if (orient->doneCap >= target && orient->stackTop < 0) return 0;
  long long used = runOrientationInner(orient, budget);
  while (orient->stackTop < 0 && !orient->done && used < budget) {
    if (orient->d1cap >= target) break;
    orient->d1cap++;
    if (orient->d1cap >= orient->cube->bestLen) { orient->done = 1; break; }
    orient->stackTop = 0;
    orient->stTwist[0] = orient->twist; orient->stFlip[0] = orient->flip; orient->stSlice[0] = orient->slice; orient->stCorner[0] = orient->corner;
    orient->stH[0] = (int8_t)orient->lb; orient->stCd[0] = (int8_t)cornerDist[orient->corner];
    orient->stPrevFace[0] = -1; orient->stPrevAxis2[0] = 0; orient->stEntered[0] = 0;
    for (int i = 0; i < 12; i++) orient->stEp[i] = orient->ep0[i];
    orient->minDeepLB = 99; for (int q = 0; q < 36; q++) orient->deepHist[q] = 0;
    used += runOrientationInner(orient, budget - used);
  }
  return used;
}

// ---------- orientations: 3 axes x {cube, inverse} ----------
static void rotXv(const int8_t *v, int8_t *o) { o[0] = v[0]; o[1] = v[2]; o[2] = (int8_t)-v[1]; }
static void rotZv(const int8_t *v, int8_t *o) { o[0] = (int8_t)-v[1]; o[1] = v[0]; o[2] = v[2]; }
static void rotationPerm(int which, int8_t *perm) { // which 1=ROT_X applied 3x, 2=ROT_Z applied 3x (as in JS reference)
  for (int i = 0; i < 54; i++) {
    int8_t q[3], m[3], t[3];
    q[0] = FL_POS[i][0]; q[1] = FL_POS[i][1]; q[2] = FL_POS[i][2];
    m[0] = FL_NOR[i][0]; m[1] = FL_NOR[i][1]; m[2] = FL_NOR[i][2];
    for (int k = 0; k < 3; k++) {
      if (which == 1) { rotXv(q, t); q[0]=t[0]; q[1]=t[1]; q[2]=t[2]; rotXv(m, t); m[0]=t[0]; m[1]=t[1]; m[2]=t[2]; }
      else { rotZv(q, t); q[0]=t[0]; q[1]=t[1]; q[2]=t[2]; rotZv(m, t); m[0]=t[0]; m[1]=t[1]; m[2]=t[2]; }
    }
    perm[i] = (int8_t)flIndexOf(q, m);
  }
}
static char letterMapOf(int axis, char ch) {
  // axis1: U->B R->R F->U D->F L->L B->D ; axis2: U->L R->U F->F D->R L->D B->B
  if (axis == 1) {
    if (ch == 'U') return 'B'; if (ch == 'F') return 'U'; if (ch == 'D') return 'F'; if (ch == 'B') return 'D'; return ch;
  } else {
    if (ch == 'U') return 'L'; if (ch == 'R') return 'U'; if (ch == 'D') return 'R'; if (ch == 'L') return 'D'; return ch;
  }
}
static void rotateFacelets(const char *s, int axis, const int8_t *perm, char *out) {
  if (axis == 0) { for (int i = 0; i < 54; i++) out[i] = s[i]; return; }
  for (int i = 0; i < 54; i++) out[i] = letterMapOf(axis, s[perm[i]]);
}
static const int AXIS_FACEMAP[3][6] = {{0,1,2,3,4,5},{2,1,3,5,4,0},{1,3,2,4,0,5}};

static long long totalNodes = 0, TOTAL_CAP_G = 0;
static int orientAvgEst(const Orient *o) {
  int e1 = o->bestEst >= 99 ? 30 : o->bestEst;
  int e2 = o->sandEst >= 99 ? 30 : o->sandEst;
  return e1 + e2;
}
static int orientEffEst(const Orient *o) {
  if (o->doneCap >= 13) return o->lb13;
  if (o->doneCap >= 12) return o->lb12;
  return o->bestEst + 2;
}
static int orientRankCmp(const Orient *a, const Orient *b) {
  if (a->bestEst != b->bestEst) return a->bestEst - b->bestEst;
  if (a->bestLen != b->bestLen) return a->bestLen - b->bestLen;
  return a->lb - b->lb;
}
static void sortOrients(Cube *cube, Orient **order) {
  for (int i = 0; i < 6; i++) order[i] = &cube->orients[i];
  for (int i = 1; i < 6; i++) { Orient *v = order[i]; int j = i - 1; while (j >= 0 && orientRankCmp(order[j], v) > 0) { order[j+1] = order[j]; j--; } order[j+1] = v; }
}
static void cubeOrderGap(int *order) {
  for (int i = 0; i < 10; i++) order[i] = i;
  for (int i = 1; i < 10; i++) {
    int v = order[i]; int j = i - 1;
    while (j >= 0) {
      int gv = cubes[v].bestLen - cubes[v].idaLB;
      int gj = cubes[order[j]].bestLen - cubes[order[j]].idaLB;
      if (gj > gv || (gj == gv && cubes[order[j]].bestLen >= cubes[v].bestLen)) break;
      order[j+1] = order[j]; j--;
    }
    order[j+1] = v;
  }
}
static int cubePotential(Cube *cube) {
  int mn = 99;
  for (int i = 0; i < 6; i++) if (cube->orients[i].bestEst < mn) mn = cube->orients[i].bestEst;
  if (mn >= 99) return 0;
  return cube->bestLen - mn;
}
static void cubeOrderPotential(int *order) {
  for (int i = 0; i < 10; i++) order[i] = i;
  for (int i = 1; i < 10; i++) {
    int v = order[i]; int j = i - 1;
    while (j >= 0) {
      int pv = cubePotential(&cubes[v]);
      int pj = cubePotential(&cubes[order[j]]);
      if (pj > pv || (pj == pv && cubes[order[j]].bestLen >= cubes[v].bestLen)) break;
      order[j+1] = order[j]; j--;
    }
    order[j+1] = v;
  }
}
static void cubeOrder(int *order) {
  for (int i = 0; i < 10; i++) order[i] = i;
  for (int i = 1; i < 10; i++) {
    int v = order[i]; int j = i - 1;
    while (j >= 0 && (cubes[order[j]].bestLen < cubes[v].bestLen || (cubes[order[j]].bestLen == cubes[v].bestLen && order[j] > v))) { order[j+1] = order[j]; j--; }
    order[j+1] = v;
  }
}
static const char *curPhase = "?";
static int runSlice(Orient *o, int target, long long slice) {
  int bestBefore = o->cube->bestLen;
  int doneBefore = o->doneCap;
  if (o->done) return 0;
  long long b = slice;
  long long remain = TOTAL_CAP_G - totalNodes;
  if (b > remain) b = remain;
  if (b <= 0) return 0;
  long long used = runToCap(o, target, b);
  totalNodes += used;
  o->nodesUsed += used;
  if (o->doneCap >= 12 && o->base12 == 0) o->base12 = o->nodesUsed;
  if (o->doneCap >= 13 && o->cost13 == 0) o->cost13 = o->nodesUsed;
  if (o->doneCap >= 14 && o->cost14 == 0) o->cost14 = o->nodesUsed;
  if (doneBefore < 13 && o->doneCap >= 13) o->cube->c13done++;
  if (doneBefore < 14 && o->doneCap >= 14) o->cube->c14done++;
#ifdef NATIVE_TEST
  if (o->cube->bestLen != bestBefore) fprintf(stderr, "GAIN %s cube %d o%d target %d nodes %lld best %d->%d doneCap %d\n", curPhase, o->cube->idx+1, (int)(o - o->cube->orients), target, totalNodes, bestBefore, o->cube->bestLen, o->doneCap);
#endif
  return totalNodes < TOTAL_CAP_G;
}

static int runSliceB(Orient *o, int target, long long slice, long long budgetEnd) {
  long long room = budgetEnd - totalNodes;
  if (room <= 0) return totalNodes < TOTAL_CAP_G;
  if (slice > room) slice = room;
  return runSlice(o, target, slice);
}

static int r14Round(long long budgetEnd, int K, int minBest) {
  Orient *olist[60];
  double pri[60];
  int cidx[60];
  long long sliceSz[60];
  int n = 0;
  for (int ci = 0; ci < 10; ci++) {
    Cube *cube = &cubes[ci];
    int best = cube->bestLen;
    if (best < minBest) continue;
    int parProxy = cube->idaLB + 2;
    if (parProxy < 14) parProxy = 14;
    if (parProxy > 16) parProxy = 16;
    double gw = 80000.0 * parProxy * parProxy * (2.0 * best - 1.0) / ((double)best * best * (best - 1.0) * (best - 1.0));
    double base = best >= 20 ? 1.15 : best == 19 ? 1.0 : best == 18 ? 0.55 : 0.3;
    double slackF = 0.6 + 0.12 * (best - parProxy);
    if (slackF < 0.6) slackF = 0.6;
    if (slackF > 1.35) slackF = 1.35;
    double eMoves = base * slackF;
    Orient *oo[6]; sortOrients(cube, oo);
    int rankOf[6];
    for (int r = 0; r < 6; r++) rankOf[oo[r] - cube->orients] = r;
    for (int oi = 0; oi < 6; oi++) {
      Orient *o = &cube->orients[oi];
      if (o->doneCap != 13 || o->done) continue;
      long long c13 = o->cost13 ? o->cost13 : o->nodesUsed;
      long long estLive = (long long)o->live13 * 450;
      long long estTotal = c13 * 9;
      long long hi = c13 * 18;
      if (estLive > estTotal) estTotal = estLive < hi ? estLive : hi;
      long long spent = o->nodesUsed - c13;
      if (spent >= estTotal) estTotal = spent + 1000000;
      if (estTotal < 1000000) estTotal = 1000000;
      int lv = o->live13;
      double lf = lv < 2000 ? 0.2 : lv < 4500 ? 0.35 : lv < 6500 ? 0.55 : lv <= 30000 ? 1.0 : lv <= 80000 ? 0.8 : 0.3;
      double potF = o->lb13 <= 14 ? 1.0 : o->lb13 == 15 ? 0.45 : o->lb13 == 16 ? 1.15 : 0.8;
      int gap = best - o->bestEst;
      if (gap > 6) gap = 6;
      if (gap < 0) gap = 0;
      double gapF = 0.7 + 0.1 * gap;
      double yf = 1.0;
      int drop = o->bestEst13 - o->bestEst;
      if (drop < 0) drop = 0;
      double dropF = 1.0 + 1.2 * drop;
      double gateF = 1.0;
      if (drop == 0 && spent * 20 >= estTotal * 17) gateF = 0.35;
      else if (drop == 0 && spent * 5 >= estTotal * 3) gateF = 0.5;
      double estF = o->bestEst <= 13 ? 1.35 : 1.0;
      double rankF = rankOf[oi] == 0 ? 1.25 : rankOf[oi] == 1 ? 1.1 : 1.0;
      olist[n] = o;
      cidx[n] = ci;
      sliceSz[n] = drop >= 1 ? (estTotal - spent + 2000000) : (o->lb13 == 15 ? 800000LL : 2500000LL);
      if (sliceSz[n] < 1000000) sliceSz[n] = 1000000;
      pri[n] = lf * potF * gapF * yf * eMoves * rankF * gw * dropF * gateF * estF / (double)estTotal;
      n++;
    }
  }
  if (n == 0) return 0;
  for (int i = 1; i < n; i++) {
    Orient *v = olist[i]; double pv = pri[i]; int cv = cidx[i]; long long sv = sliceSz[i]; int j = i - 1;
    while (j >= 0 && pri[j] < pv) { olist[j+1] = olist[j]; pri[j+1] = pri[j]; cidx[j+1] = cidx[j]; sliceSz[j+1] = sliceSz[j]; j--; }
    olist[j+1] = v; pri[j+1] = pv; cidx[j+1] = cv; sliceSz[j+1] = sv;
  }
  int sliced = 0;
  int perCube[10] = {0,0,0,0,0,0,0,0,0,0};
  int pool = 0;
  for (int i = 0; i < n && totalNodes < budgetEnd && pool < K; i++) {
    Orient *o = olist[i];
    if (perCube[cidx[i]] >= 3) continue;
    perCube[cidx[i]]++;
    pool++;
    if (o->doneCap != 13 || o->done) continue;
    if (o->cube->bestLen < minBest) continue;
    o->sliced14 = 1;
    if (!runSliceB(o, 14, sliceSz[i], budgetEnd)) return -1;
    sliced = 1;
  }
  return sliced;
}
static int s15Round(long long budgetEnd, int K, int minBest) {
  Orient *olist[60];
  double pri[60];
  int cidx[60];
  long long sliceSz[60];
  int n = 0;
  for (int ci = 0; ci < 10; ci++) {
    Cube *cube = &cubes[ci];
    int best = cube->bestLen;
    if (best < minBest) continue;
    int parProxy = cube->idaLB + 2;
    if (parProxy < 14) parProxy = 14;
    if (parProxy > 16) parProxy = 16;
    double gw = 80000.0 * parProxy * parProxy * (2.0 * best - 1.0) / ((double)best * best * (best - 1.0) * (best - 1.0));
    double eMoves = best >= 20 ? 1.0 : best == 19 ? 0.85 : best == 18 ? 0.5 : 0.25;
    Orient *oo[6]; sortOrients(cube, oo);
    int rankOf[6];
    for (int r = 0; r < 6; r++) rankOf[oo[r] - cube->orients] = r;
    for (int oi = 0; oi < 6; oi++) {
      Orient *o = &cube->orients[oi];
      if (o->doneCap != 14 || o->done || o->lb14 >= best) continue;
      long long d14 = (o->cost14 ? o->cost14 : o->nodesUsed) - (o->cost13 ? o->cost13 : 0);
      long long estTotal = d14 * 10;
      long long spent = o->nodesUsed - (o->cost14 ? o->cost14 : o->nodesUsed);
      if (spent >= estTotal) estTotal = spent + 1000000;
      if (estTotal < 1000000) estTotal = 1000000;
      int lv = o->live14;
      double lf = lv < 2000 ? 1.0 : lv < 8000 ? 0.85 : lv < 30000 ? 0.7 : 0.5;
      int gap = best - o->bestEst;
      if (gap > 6) gap = 6;
      if (gap < 0) gap = 0;
      double gapF = 0.7 + 0.1 * gap;
      int drop = o->bestEst14 - o->bestEst;
      if (drop < 0) drop = 0;
      double dropF = 1.0 + 1.2 * drop;
      double gateF = (drop == 0 && spent * 5 >= estTotal * 3) ? 0.6 : 1.0;
      double rankF = rankOf[oi] == 0 ? 1.25 : rankOf[oi] == 1 ? 1.1 : 1.0;
      olist[n] = o;
      cidx[n] = ci;
      sliceSz[n] = drop >= 1 ? (estTotal - spent + 3000000) : 3000000LL;
      if (sliceSz[n] < 1000000) sliceSz[n] = 1000000;
      pri[n] = lf * gapF * eMoves * rankF * gw * dropF * gateF / (double)estTotal;
      n++;
    }
  }
  if (n == 0) return 0;
  for (int i = 1; i < n; i++) {
    Orient *v = olist[i]; double pv = pri[i]; int cv = cidx[i]; long long sv = sliceSz[i]; int j = i - 1;
    while (j >= 0 && pri[j] < pv) { olist[j+1] = olist[j]; pri[j+1] = pri[j]; cidx[j+1] = cidx[j]; sliceSz[j+1] = sliceSz[j]; j--; }
    olist[j+1] = v; pri[j+1] = pv; cidx[j+1] = cv; sliceSz[j+1] = sv;
  }
  int sliced = 0;
  int perCube[10] = {0,0,0,0,0,0,0,0,0,0};
  int pool = 0;
  for (int i = 0; i < n && totalNodes < budgetEnd && pool < K; i++) {
    Orient *o = olist[i];
    if (perCube[cidx[i]] >= 3) continue;
    perCube[cidx[i]]++;
    pool++;
    if (o->doneCap != 14 || o->done) continue;
    if (o->cube->bestLen < minBest || o->lb14 >= o->cube->bestLen) continue;
    if (!runSliceB(o, 15, sliceSz[i], budgetEnd)) return -1;
    sliced = 1;
  }
  return sliced;
}
__attribute__((export_name("solveAll"))) void solveAll(long long totalCap);
__attribute__((export_name("initSolver"))) void initSolver(void);
__attribute__((export_name("getInputPtr"))) char *getInputPtr(void);
__attribute__((export_name("getOutputPtr"))) int8_t *getOutputPtr(void);
__attribute__((export_name("getNodes"))) long long getNodes(void);
__attribute__((export_name("getUseReduced"))) int getUseReduced(void);

static char inputBuf[10 * 64];
static int8_t outputBuf[10 * 64];
char *getInputPtr(void) { return inputBuf; }
int8_t *getOutputPtr(void) { return outputBuf; }
long long getNodes(void) { return totalNodes; }
int getUseReduced(void) { return useReduced; }

static void buildCornerPDB(void);
static void buildEdgePDB(void);
static void buildRankTables(void);
void initSolver(void) {
  for (int i = 0; i < 8; i++) { IDc.cp[i] = (int8_t)i; IDc.co[i] = 0; }
  for (int i = 0; i < 12; i++) { IDc.ep[i] = (int8_t)i; IDc.eo[i] = 0; }
  for (int f = 0; f < 6; f++) {
    Cubie c = IDc;
    for (int p = 0; p < 3; p++) { Cubie tmp; mulC(&c, &BASIC[f], &tmp); c = tmp; MOVES[f*3+p] = c; }
  }
  for (int m = 0; m < 18; m++) {
    for (int i = 0; i < 8; i++) { mCp[m*8+i] = MOVES[m].cp[i]; mCo[m*8+i] = MOVES[m].co[i]; }
    for (int i = 0; i < 12; i++) { mEp[m*12+i] = MOVES[m].ep[i]; mEo[m*12+i] = MOVES[m].eo[i]; }
    faceOf[m] = (int8_t)(m / 3); axisOf[m] = (int8_t)((m / 3) % 3);
  }
  for (int pf = -1; pf < 6; pf++) for (int a2 = 0; a2 < 2; a2++) {
    int li = (pf + 1) * 2 + a2; int n = 0;
    for (int m = 0; m < 18; m++) {
      int face = m / 3, axis = face % 3;
      if (face == pf) continue;
      if (pf >= 0 && axis == pf % 3) { if (face < pf) continue; if (a2) continue; }
      moveLists[li][n++] = (int8_t)m;
    }
    moveListLen[li] = n;
  }
  for (int n = 0; n <= 12; n++) { Cnk[n][0] = 1; for (int k = 1; k <= n; k++) Cnk[n][k] = (k <= n - 1 ? Cnk[n-1][k-1] : 0) + (k <= n - 1 ? Cnk[n-1][k] : 0); Cnk[n][n] = 1; }
  // fix Cnk edges: recompute cleanly
  for (int n = 0; n <= 12; n++) for (int k = 0; k <= 12; k++) Cnk[n][k] = 0;
  for (int n = 0; n <= 12; n++) { Cnk[n][0] = 1; Cnk[n][n] = 1; for (int k = 1; k < n; k++) Cnk[n][k] = Cnk[n-1][k-1] + Cnk[n-1][k]; }
  POP8[0] = 0; for (int i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
#ifdef NATIVE_TEST
  clock_t _t0 = clock(); clock_t _tp = _t0;
#define ITIME(name) do { clock_t _tn = clock(); fprintf(stderr, "init %-18s %.2fs\n", name, (double)(_tn-_tp)/CLOCKS_PER_SEC); _tp = _tn; } while (0)
#else
#define ITIME(name) do {} while (0)
#endif
  buildMoveTables();
  ITIME("moveTables");
  static const int ALLM[18] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17};
  bfs2(2187, twistMove, 495, sliceMove, 0, SLICE_GOAL, ALLM, 18, pTwistSlice);
  bfs2(2048, flipMove, 495, sliceMove, 0, SLICE_GOAL, ALLM, 18, pFlipSlice);
  bfs2(2187, twistMove, 2048, flipMove, 0, 0, ALLM, 18, pTwistFlip);
  bfs2(40320, cornerMove, 24, slicePermMove, 0, 0, P2_MOVES, 10, pCornerSP);
  bfs2(40320, udEdgeMove, 24, slicePermMove, 0, 0, P2_MOVES, 10, pEdgeSP);
  bfs1(40320, cornerMove, 0, ALLM, 18, cornerDist);
  ITIME("pairwiseBFS");
  buildPhase2Frontier();
  ITIME("phase2Frontier");
  buildSymmetries();
  ITIME("symmetries");
  buildReducedTable();
  ITIME("reducedTable");
  buildRankTables();
  ITIME("rankTables");
  buildCornerPDB();
  ITIME("cornerPDB");
  buildEdgePDB();
  ITIME("edgePDB");
#ifdef NO_SANDWICH
  useSandwich = 0;
#else
  buildSandwich();
#endif
  ITIME("sandwich");
  memoClear();
}

static int idaSlice(Cube *cube, long long slice);
static void setupCubes(void) {
  int8_t perm1[54], perm2[54];
  rotationPerm(1, perm1); rotationPerm(2, perm2);
  for (int ci = 0; ci < 10; ci++) {
    Cube *cube = &cubes[ci];
    cube->idx = ci; cube->bestLen = 99; cube->bestMoveLen = 0; cube->c13done = 0; cube->c14done = 0;
    char facelets[55];
    for (int i = 0; i < 54; i++) facelets[i] = inputBuf[ci * 64 + i];
    facelets[54] = 0;
    int oi = 0;
    for (int axis = 0; axis < 3; axis++) {
      char rot[55];
      rotateFacelets(facelets, axis, axis == 1 ? perm1 : perm2, rot);
      Cubie cubie; parseFacelets(rot, &cubie);
      for (int inv = 0; inv < 2; inv++) {
        Cubie c;
        if (inv) inverseCube(&cubie, &c); else c = cubie;
        Orient *o = &cube->orients[oi++];
        o->cube = cube;
        for (int i = 0; i < 12; i++) o->ep0[i] = c.ep[i];
        o->twist = twistCoord(c.co); o->flip = flipCoord(c.eo); o->slice = sliceCoord(c.ep);
        int lb2a = pTwistSlice[o->twist*495+o->slice], lb2b = pFlipSlice[o->flip*495+o->slice];
        o->lb2 = lb2a > lb2b ? lb2a : lb2b;
        int tf = pTwistFlip[o->twist*2048+o->flip];
        o->lb = o->lb2 > tf ? o->lb2 : tf;
        o->corner = cornerCoord(c.cp);
        for (int f = 0; f < 6; f++) o->faceMap[f] = AXIS_FACEMAP[axis][f];
        o->inverted = inv;
        if (axis == 0 && inv == 0) {
          cube->idaTwist0 = o->twist; cube->idaFlip0 = o->flip; cube->idaSlice0 = o->slice; cube->idaCorner0 = o->corner;
          for (int i = 0; i < 12; i++) cube->idaEp0[i] = c.ep[i];
          cube->idaUd0 = udOrderOf(c.ep);
          cube->idaLB = idaEntryH(o->twist, o->flip, o->slice, o->corner, cube->idaUd0);
          cube->idaStatus = 0; cube->idaStackTop = -1;
        }
        o->bestLen = 99; o->bestEst = 99; o->sandEst = 99; o->minDeepLB = 99; o->lb12 = 99; o->lb13 = 99; o->lb14 = 99; o->live13 = 0; o->live14 = 0; o->bestEst13 = 99; o->bestEst14 = 99; o->sliced14 = 0; o->nodesUsed = 0; o->cost13 = 0; o->base12 = 0; o->cost14 = 0; for (int q = 0; q < 36; q++) o->deepHist[q] = 0;
        o->stackTop = -1; o->d1cap = 0; o->done = 0; o->doneCap = -1;
      }
    }
    // sort orients by lb (stable insertion)
    for (int i = 1; i < 6; i++) {
      Orient tmp = cube->orients[i]; int j = i - 1;
      while (j >= 0 && cube->orients[j].lb > tmp.lb) { cube->orients[j+1] = cube->orients[j]; j--; }
      cube->orients[j+1] = tmp;
      cube->orients[j+1].cube = cube;
    }
    for (int i = 0; i < 6; i++) cube->orients[i].cube = cube;
  }
}

#ifdef NATIVE_TEST
static void printCubeOrients(int ci, const char *tag) {
  Cube *cube = &cubes[ci];
  fprintf(stderr, "%s cube %d best=%d orients:\n", tag, ci+1, cube->bestLen);
  for (int oi = 0; oi < 6; oi++) {
    Orient *o = &cube->orients[oi];
    fprintf(stderr, "  o%d inv=%d fm=%d%d%d%d%d%d lb=%d sand=%d bestEst=%d oBest=%d doneCap=%d nodes=%lld cost13=%lld lb12=%d lb13=%d live13=%d lb14=%d live14=%d\n", oi, o->inverted, o->faceMap[0],o->faceMap[1],o->faceMap[2],o->faceMap[3],o->faceMap[4],o->faceMap[5], o->lb, o->sandEst, o->bestEst, o->bestLen, o->doneCap, o->nodesUsed, o->cost13, o->lb12, o->lb13, o->live13, o->lb14, o->live14);
  }
}
#endif

static long long orientRemainEst(Orient *o, int cap) {
  long long est, spent;
  if (cap >= 15) {
    est = o->cost13 ? o->cost13 * 30 : (o->base12 ? o->base12 * 200 + 2000000LL : o->nodesUsed * 200 + 2000000LL);
    spent = o->nodesUsed - (o->cost13 ? o->cost13 : o->base12);
  } else if (o->cost13) {
    est = o->cost13 * 6; spent = o->nodesUsed - o->cost13;
  } else if (o->base12) {
    est = o->base12 * 40 + 500000LL; spent = o->nodesUsed - o->base12;
  } else {
    est = o->nodesUsed * 200 + 1000000LL; spent = 0;
  }
  long long rem = est - spent;
  return rem < 400000LL ? 400000LL : rem;
}
static void sortOrientGlobal(Orient **olist, int n, int cap) {
  for (int i = 1; i < n; i++) {
    Orient *v = olist[i]; int j = i - 1;
    while (j >= 0) {
      Orient *u = olist[j];
      int pu = u->cube->bestLen - orientEffEst(u);
      int pv = v->cube->bestLen - orientEffEst(v);
      long long ru = orientRemainEst(u, cap), rv = orientRemainEst(v, cap);
      int cmp = 0;
      if (pu != pv) cmp = pv - pu;
      else if (orientEffEst(u) != orientEffEst(v)) cmp = orientEffEst(u) - orientEffEst(v);
      else cmp = ru < rv ? -1 : (ru > rv ? 1 : u->bestEst - v->bestEst);
      if (cmp <= 0) break;
      olist[j+1] = olist[j]; j--;
    }
    olist[j+1] = v;
  }
}
void solveAll(long long totalCap) {
  TOTAL_CAP_G = totalCap;
  totalNodes = 0;
  memoClear();
  excMemoClear();
  sandMemoClear();
  setupCubes();
  curPhase = "A";
  // Phase A: cap11 all orientations
  for (int ci = 0; ci < 10; ci++) for (int oi = 0; oi < 6; oi++) { if (!runSlice(&cubes[ci].orients[oi], 11, 2000000LL)) goto fallback; }
#ifdef NATIVE_TEST
  fprintf(stderr, "after A nodes=%lld best:", totalNodes); for (int i = 0; i < 10; i++) fprintf(stderr, " %d", cubes[i].bestLen); fprintf(stderr, "\n");
#endif
  curPhase = "B";
  // Phase B: cap12 completions, all orientations
  for (int ci = 0; ci < 10; ci++) for (int oi = 0; oi < 6; oi++) {
    while (cubes[ci].orients[oi].doneCap < 12 && totalNodes < TOTAL_CAP_G) { if (!runSlice(&cubes[ci].orients[oi], 12, 4000000LL)) goto fallback; }
  }
#ifdef NATIVE_TEST
  fprintf(stderr, "after B nodes=%lld best:", totalNodes); for (int i = 0; i < 10; i++) fprintf(stderr, " %d", cubes[i].bestLen); fprintf(stderr, "\n");
#endif
  curPhase = "C13";
  // Structured scheduler v4: cap13 completions by rank, cap14 breadth
  // slices, cap13 tail, promise-driven cap14 completions, cap15 slices.
  {
    long long bC13 = TOTAL_CAP_G * 44 / 100;
    long long bR14a = TOTAL_CAP_G * 62 / 100;
    long long bC13b = TOTAL_CAP_G * 79 / 100;
    long long bR14 = TOTAL_CAP_G * 82 / 100;
    long long bS15 = TOTAL_CAP_G * 96 / 100;
    // C13: cap13 r0 (best>=18), r1 (best>=20-start or cheap base12), r2 (best>=20), rank-major
    {
      int startBest[10];
      for (int i = 0; i < 10; i++) startBest[i] = cubes[i].bestLen;
      // pass0: cubes starting best>=20 get r0+r1+r2 completions first (their r2 gain orients starve under rank-major budget)
      {
        int order[10]; cubeOrder(order);
        for (int k = 0; k < 10 && totalNodes < bC13; k++) {
          Cube *cube = &cubes[order[k]];
          if (startBest[order[k]] < 20) continue;
          Orient *oo[6]; sortOrients(cube, oo);
          for (int rank = 0; rank < 3 && totalNodes < bC13; rank++) {
            while (oo[rank]->doneCap < 13 && totalNodes < bC13) { if (!runSliceB(oo[rank], 13, 2000000LL, bC13)) goto fallback; }
          }
        }
      }
      for (int rank = 0; rank < 3; rank++) {
        int order[10]; cubeOrder(order);
        for (int k = 0; k < 10 && totalNodes < bC13; k++) {
          Cube *cube = &cubes[order[k]];
          Orient *oo[6]; sortOrients(cube, oo);
          int need = cube->bestLen >= 20 ? 3 : cube->bestLen >= 19 ? 2 : cube->bestLen >= 18 ? (oo[1]->base12 <= 400000 ? 2 : 1) : 0;
          if (rank >= need) continue;
          if (rank == 1 && startBest[order[k]] < 20 && oo[1]->base12 > 120000 && cube->bestLen != 18) continue;
          while (oo[rank]->doneCap < 13 && totalNodes < bC13) { if (!runSliceB(oo[rank], 13, 2000000LL, bC13)) goto fallback; }
        }
      }
    }
#ifdef NATIVE_TEST
    fprintf(stderr, "C13 nodes=%lld best:", totalNodes); for (int i = 0; i < 10; i++) fprintf(stderr, " %d", cubes[i].bestLen); fprintf(stderr, "\n");
#endif
    // R14a: cap14 priority rounds over C13 completions
    curPhase = "R14";
    for (int round = 0; round < 40 && totalNodes < bR14a; round++) {
      int r = r14Round(bR14a, 4, 18);
      if (r < 0) goto fallback;
      if (r == 0) break;
    }
#ifdef NATIVE_TEST
    fprintf(stderr, "R14a nodes=%lld best:", totalNodes); for (int i = 0; i < 10; i++) fprintf(stderr, " %d", cubes[i].bestLen); fprintf(stderr, "\n");
#endif
    // C13b: cap13 tails cheap-first (best>=19), then best==18 r1/r2
    curPhase = "C13b";
    {
      Orient *olist[60];
      int n = 0;
      for (int ci = 0; ci < 10; ci++) {
        if (cubes[ci].bestLen < 19) continue;
        for (int oi = 0; oi < 6; oi++) { Orient *o = &cubes[ci].orients[oi]; if (o->doneCap < 13 && !o->done) olist[n++] = o; }
      }
      for (int i = 1; i < n; i++) {
        Orient *v = olist[i]; int j = i - 1;
        while (j >= 0 && olist[j]->base12 > v->base12) { olist[j+1] = olist[j]; j--; }
        olist[j+1] = v;
      }
      for (int i = 0; i < n && totalNodes < bC13b; i++) {
        while (olist[i]->doneCap < 13 && !olist[i]->done && totalNodes < bC13b) { if (!runSliceB(olist[i], 13, 2000000LL, bC13b)) goto fallback; }
      }
      int order[10]; cubeOrderPotential(order);
      for (int k = 0; k < 10 && totalNodes < bC13b; k++) {
        Cube *cube = &cubes[order[k]];
        if (cube->bestLen != 18) continue;
        Orient *oo[6]; sortOrients(cube, oo);
        for (int rank = 1; rank < 3 && totalNodes < bC13b; rank++) {
          while (oo[rank]->doneCap < 13 && !oo[rank]->done && totalNodes < bC13b) { if (!runSliceB(oo[rank], 13, 2000000LL, bC13b)) goto fallback; }
        }
      }
    }
#ifdef NATIVE_TEST
    fprintf(stderr, "C13b nodes=%lld best:", totalNodes); for (int i = 0; i < 10; i++) fprintf(stderr, " %d", cubes[i].bestLen); fprintf(stderr, "\n");
#endif
    // R14b: cap14 priority rounds over all doneCap13 orients
    curPhase = "R14";
    for (int round = 0; round < 40 && totalNodes < bR14; round++) {
      int r = r14Round(bR14, 8, 18);
      if (r < 0) goto fallback;
      if (r == 0) break;
    }
#ifdef NATIVE_TEST
    fprintf(stderr, "R14 nodes=%lld best:", totalNodes); for (int i = 0; i < 10; i++) fprintf(stderr, " %d", cubes[i].bestLen); fprintf(stderr, "\n");
#endif
    // S15: cap15 priority rounds
    curPhase = "S15";
    for (int round = 0; round < 40 && totalNodes < bS15; round++) {
      int r = s15Round(bS15, 8, 18);
      if (r < 0) goto fallback;
      if (r == 0) break;
    }
#ifdef NATIVE_TEST
    fprintf(stderr, "S15 nodes=%lld best:", totalNodes); for (int i = 0; i < 10; i++) fprintf(stderr, " %d", cubes[i].bestLen); fprintf(stderr, "\n");
#endif
    // Mop-up: finish started cap13, cap14 round, selective cap13, cap15 round, cap13 tails, alternating rounds
    curPhase = "MOP";
    {
      Orient *olist[60];
      int n = 0;
      // phase 1+2: unified cap13 (started searches + selective rank<=1/bestEst<=14/oBest>best),
      // ordered lb12 desc then base12 asc, budget reserves room for cap14 rounds
      {
        long long cap13End = TOTAL_CAP_G - TOTAL_CAP_G * 86 / 1000;
        if (cap13End < totalNodes) cap13End = totalNodes;
        for (int ci = 0; ci < 10; ci++) {
          Cube *cube = &cubes[ci];
          int best = cube->bestLen;
          if (best < 17) continue;
          Orient *oo[6]; sortOrients(cube, oo);
          int rankOf[6];
          for (int r = 0; r < 6; r++) rankOf[oo[r] - cube->orients] = r;
          for (int oi = 0; oi < 6; oi++) {
            Orient *o = &cube->orients[oi];
            if (o->doneCap >= 13 || o->done) continue;
            int partial = o->nodesUsed > o->base12;
            int selective = rankOf[oi] < 2 && o->bestEst <= 14 && o->bestLen > best;
            if (partial || selective) olist[n++] = o;
          }
        }
        for (int i = 1; i < n; i++) {
          Orient *v = olist[i]; int j = i - 1;
          while (j >= 0 && (olist[j]->lb12 < v->lb12 || (olist[j]->lb12 == v->lb12 && olist[j]->base12 > v->base12))) { olist[j+1] = olist[j]; j--; }
          olist[j+1] = v;
        }
        for (int i = 0; i < n && totalNodes < cap13End; i++) {
          while (olist[i]->doneCap < 13 && !olist[i]->done && totalNodes < cap13End) { if (!runSliceB(olist[i], 13, 2000000LL, cap13End)) goto fallback; }
        }
      }
      // phase 3: cap14 round, capped spend so later phases keep budget
      long long p3End = totalNodes + TOTAL_CAP_G * 6 / 100;
      if (p3End > TOTAL_CAP_G) p3End = TOTAL_CAP_G;
      int r0 = r14Round(p3End, 8, 17);
      if (r0 < 0) goto fallback;
      // phase 4: cap15 round
      int r0b = s15Round(TOTAL_CAP_G, 8, 17);
      if (r0b < 0) goto fallback;
      // phase 5: alternating cap14/cap15 rounds
      for (int iter = 0; iter < 40 && totalNodes < TOTAL_CAP_G; iter++) {
        int r1 = r14Round(TOTAL_CAP_G, 8, 17);
        if (r1 < 0) goto fallback;
        int r2 = s15Round(TOTAL_CAP_G, 8, 17);
        if (r2 < 0) goto fallback;
        if (r1 == 0 && r2 == 0) break;
      }
      // phase 6: full cap13 tails cheap-first
      n = 0;
      for (int ci = 0; ci < 10; ci++) {
        if (cubes[ci].bestLen < 17) continue;
        for (int oi = 0; oi < 6; oi++) { Orient *o = &cubes[ci].orients[oi]; if (o->doneCap < 13 && !o->done) olist[n++] = o; }
      }
      for (int i = 1; i < n; i++) {
        Orient *v = olist[i]; int j = i - 1;
        while (j >= 0 && olist[j]->base12 > v->base12) { olist[j+1] = olist[j]; j--; }
        olist[j+1] = v;
      }
      for (int i = 0; i < n && totalNodes < TOTAL_CAP_G; i++) {
        while (olist[i]->doneCap < 13 && !olist[i]->done && totalNodes < TOTAL_CAP_G) { if (!runSlice(olist[i], 13, 2000000LL)) goto fallback; }
      }
    }
  }
fallback:
#ifdef NATIVE_TEST
  fprintf(stderr, "END nodes=%lld p1Entries=%lld p2Nodes=%lld hEntries=%lld p2Calls=%lld\n", totalNodes, p1Entries, p2Nodes, hEntries, p2Calls);
  for (int ci = 0; ci < 10; ci++) printCubeOrients(ci, "END");
#endif
  for (int ci = 0; ci < 10; ci++) {
    Cube *cube = &cubes[ci];
    int guard = 0;
    while (cube->bestMoveLen == 0 && guard++ < 200) {
      long long savedCap = TOTAL_CAP_G;
      TOTAL_CAP_G = totalNodes + 100000000LL;
      for (int oi = 0; oi < 6; oi++) runToCap(&cube->orients[oi], 20, 500000LL);
      TOTAL_CAP_G = savedCap;
      totalNodes = savedCap; // fallback nodes do not count against cap reporting
    }
  }
  for (int ci = 0; ci < 10; ci++) {
    outputBuf[ci*64] = (int8_t)cubes[ci].bestMoveLen;
    for (int i = 0; i < cubes[ci].bestMoveLen && i < 40; i++) outputBuf[ci*64+1+i] = cubes[ci].bestMoves[i];
  }
}

// ---------- corner PDB (corner+twist, 16-symmetry reduced) ----------
static uint16_t cornerSymT[40320][16];
static uint8_t cornerPDB[168*40320];
static uint32_t unrankPacked[40320];
static uint32_t unrankEncPacked[40320];
static int maskIdxTab[256];
static int rank4Tab[256];
static uint32_t encHalf[4096];
static inline int enc8Packed(uint32_t pk) {
  uint32_t lo = encHalf[pk & 0xFFF], hi = encHalf[(pk >> 12) & 0xFFF];
  int mask = (int)(lo & 15) | (int)((hi & 15) << 4);
  int lowKey = (int)((lo >> 4) & 0xFF) | (int)(((hi >> 4) & 0xFF) << (2 * (int)((lo >> 12) & 7)));
  int highKey = (int)((lo >> 15) & 0xFF) | (int)(((hi >> 15) & 0xFF) << (2 * (int)((lo >> 23) & 7)));
  return (maskIdxTab[mask] * 24 + rank4Tab[lowKey]) * 24 + rank4Tab[highKey];
}
static inline int enc8(const int8_t *p) {
  uint32_t pk = 0;
  for (int i = 0; i < 8; i++) pk |= (uint32_t)p[i] << (3 * i);
  return enc8Packed(pk);
}
static void buildRankTables(void) {
  int8_t tmp[8];
  for (int r = 0; r < 40320; r++) { unrank8(r, tmp); uint32_t v = 0; for (int i = 0; i < 8; i++) v |= (uint32_t)tmp[i] << (3*i); unrankPacked[r] = v; }
  int mi = 0;
  for (int m = 0; m < 256; m++) maskIdxTab[m] = (POP8[m] == 4) ? mi++ : -1;
  for (int k = 0; k < 256; k++) {
    int v[4] = {k & 3, (k >> 2) & 3, (k >> 4) & 3, (k >> 6) & 3};
    int r = 0, mask = 0;
    for (int i = 0; i < 4; i++) { r = r * (4 - i) + v[i] - POP8[mask & ((1 << v[i]) - 1)]; mask |= 1 << v[i]; }
    rank4Tab[k] = r;
  }
  for (int h = 0; h < 4096; h++) {
    int mask = 0, lowKey = 0, highKey = 0, li = 0, hi2 = 0;
    for (int i = 0; i < 4; i++) { int v = (h >> (3*i)) & 7; if (v < 4) { mask |= 1 << i; lowKey |= v << (2*li); li++; } else { highKey |= (v-4) << (2*hi2); hi2++; } }
    encHalf[h] = (uint32_t)mask | ((uint32_t)lowKey << 4) | ((uint32_t)li << 12) | ((uint32_t)highKey << 15) | ((uint32_t)hi2 << 23);
  }
  for (int r = 0; r < 40320; r++) {
    uint32_t pk = unrankPacked[r];
    for (int i = 0; i < 8; i++) tmp[i] = (int8_t)((pk >> (3*i)) & 7);
    unrankEncPacked[enc8(tmp)] = pk;
  }
}
static const int8_t CPOS[8][3] = {{1,1,1},{-1,1,1},{-1,1,-1},{1,1,-1},{1,-1,1},{-1,-1,1},{-1,-1,-1},{1,-1,-1}};
static void buildCornerPDB(void) {
  if (!useReduced) return;
  // cornerSym via permutation conjugation cp'[Pc(i)] = Pc(cp[i]); verify vs facelet sym, fallback if mismatch
  int conjOk = 1;
  int8_t Pc[16][8];
  for (int s = 0; s < NSYM; s++) for (int i = 0; i < 8; i++) {
    int8_t q[3]; applyM(&udMats[s], CPOS[i], q);
    Pc[s][i] = -1;
    for (int j = 0; j < 8; j++) if (CPOS[j][0]==q[0] && CPOS[j][1]==q[1] && CPOS[j][2]==q[2]) Pc[s][i] = (int8_t)j;
    if (Pc[s][i] < 0) conjOk = 0;
  }
  if (conjOk) {
    int samples[6] = {0, 1, 7777, 12345, 40319, 20240};
    for (int s = 0; s < NSYM && conjOk; s++) for (int k = 0; k < 6; k++) {
      int c = samples[k];
      Cubie cb; unrank8(c, cb.cp);
      for (int i = 0; i < 8; i++) cb.co[i] = 0;
      for (int i = 0; i < 12; i++) { cb.ep[i] = (int8_t)i; cb.eo[i] = 0; }
      Cubie sc; symCubie(&cb, &udMats[s], &sc);
      int8_t cp2[8]; for (int i = 0; i < 8; i++) cp2[Pc[s][i]] = Pc[s][cb.cp[i]];
      if (rank8(cp2) != cornerCoord(sc.cp)) conjOk = 0;
    }
  }
  for (int s = 0; s < NSYM; s++) {
    for (int c = 0; c < 40320; c++) {
      if (conjOk) {
        uint32_t pk = unrankPacked[c]; int8_t cp2[8];
        for (int i = 0; i < 8; i++) cp2[Pc[s][i]] = Pc[s][(pk >> (3*i)) & 7];
        cornerSymT[c][s] = (uint16_t)rank8(cp2);
      } else {
        Cubie cb; unrank8(c, cb.cp);
        for (int i = 0; i < 8; i++) cb.co[i] = 0;
        for (int i = 0; i < 12; i++) { cb.ep[i] = (int8_t)i; cb.eo[i] = 0; }
        Cubie sc; symCubie(&cb, &udMats[s], &sc);
        cornerSymT[c][s] = (uint16_t)cornerCoord(sc.cp);
      }
    }
  }
  int SZ = NTWISTCLASS * 40320;
  for (int i = 0; i < SZ; i++) cornerPDB[i] = 255;
  cornerPDB[0] = 0;
  for (int d = 0; ; d++) {
    int nd = d + 1, any = 0;
    int idx = 0;
    for (int cls = 0; cls < NTWISTCLASS; cls++) {
      int t = twistRepVal[cls];
      for (int c = 0; c < 40320; c++, idx++) {
        if (cornerPDB[idx] != d) continue;
        int cb = c * 18, tb = t * 18;
        for (int m = 0; m < 18; m++) {
          int c2 = cornerMove[cb+m], t2 = twistMove[tb+m];
          int cls2 = twistClass[t2];
          int cmin = cornerSymT[c2][twistCandSyms[t2][0]];
          for (int ci2 = 1; ci2 < twistCandCount[t2]; ci2++) { int v = cornerSymT[c2][twistCandSyms[t2][ci2]]; if (v < cmin) cmin = v; }
          int idx2 = cls2 * 40320 + cmin;
          if (cornerPDB[idx2] == 255) { cornerPDB[idx2] = (uint8_t)nd; any = 1; }
        }
      }
    }
    if (!any) break;
  }
}
static int cornerPDBdist(int corner, int twist) {
  if (!useReduced) return cornerDist[corner];
  int cmin = cornerSymT[corner][twistCandSyms[twist][0]];
  for (int i = 1; i < twistCandCount[twist]; i++) { int v = cornerSymT[corner][twistCandSyms[twist][i]]; if (v < cmin) cmin = v; }
  return cornerPDB[twistClass[twist] * 40320 + cmin];
}
// ---------- edge PDB (slice + UD-edge order) ----------
static uint8_t edgePDB[495*40320];
static uint8_t edgePDBfull[495*40320];
static uint8_t udPermTable[495][18][8];
static void slicePositions(int r0, int *pos) {
  int r = r0;
  for (int k = 3; k >= 0; k--) { int p = k; while (cnk(p+1, k+1) <= r) p++; pos[k] = p; r -= cnk(p, k+1); }
}
static int useEdgeRed = 0;
static int sliceClass[495], sliceRepVal[495], sliceCandSyms[495][16], sliceCandCount[495];
static int NSLICECLASS = 0;
static uint8_t udSymPerm[16][495][8];
static void buildUdSymPerm(void) {
  for (int s = 0; s < NSYM; s++) {
    int inv[12];
    for (int i = 0; i < 12; i++) inv[edgePc[s][i]] = i;
    for (int slice = 0; slice < 495; slice++) {
      int pos[4]; slicePositions(slice, pos);
      int isSlice[12] = {0,0,0,0,0,0,0,0,0,0,0,0};
      for (int k = 0; k < 4; k++) isSlice[pos[k]] = 1;
      int idxOfPos[12], ui = 0;
      for (int i = 0; i < 12; i++) idxOfPos[i] = isSlice[i] ? -1 : ui++;
      int imgSlice = sliceSym[s][slice];
      int pos2[4]; slicePositions(imgSlice, pos2);
      int isSlice2[12] = {0,0,0,0,0,0,0,0,0,0,0,0};
      for (int k = 0; k < 4; k++) isSlice2[pos2[k]] = 1;
      int k = 0;
      for (int j = 0; j < 12; j++) if (!isSlice2[j]) udSymPerm[s][slice][k++] = (uint8_t)idxOfPos[inv[j]];
    }
  }
}
static int udSymImage(int s, int slice, int uo) {
  uint32_t pk = unrankEncPacked[uo];
  uint32_t npk = 0;
  for (int k = 0; k < 8; k++) npk |= (uint32_t)edgePc[s][(pk >> (3 * udSymPerm[s][slice][k])) & 7] << (3*k);
  return enc8Packed(npk);
}
static int canonEdgeIdx(int slice, int uo) {
  int best = udSymImage(sliceCandSyms[slice][0], slice, uo);
  for (int i = 1; i < sliceCandCount[slice]; i++) { int v = udSymImage(sliceCandSyms[slice][i], slice, uo); if (v < best) best = v; }
  return sliceClass[slice] * 40320 + best;
}
static int buildEdgePDBReduced(void) {
  if (!useReduced) return 0;
  buildUdSymPerm();
  // slice classes by min sliceSym image
  int classOfRep[495];
  for (int i = 0; i < 495; i++) classOfRep[i] = -1;
  NSLICECLASS = 0;
  for (int r = 0; r < 495; r++) {
    int mn = sliceSym[0][r];
    for (int s = 1; s < NSYM; s++) if (sliceSym[s][r] < mn) mn = sliceSym[s][r];
    int cnt = 0;
    for (int s = 0; s < NSYM; s++) if (sliceSym[s][r] == mn) sliceCandSyms[r][cnt++] = s;
    sliceCandCount[r] = cnt;
    if (classOfRep[mn] < 0) { classOfRep[mn] = NSLICECLASS; sliceRepVal[NSLICECLASS] = mn; NSLICECLASS++; }
    sliceClass[r] = classOfRep[mn];
  }
  // verify udSymImage vs full cubie sym on random scrambles
  rngState = 777001u;
  for (int trial = 0; trial < 300; trial++) {
    Cubie c = IDc, tmp;
    for (int k = 0; k < 20; k++) { mulC(&c, &MOVES[rnd32() % 18], &tmp); c = tmp; }
    int sl = sliceCoord(c.ep), uo = udOrderOf(c.ep);
    for (int s = 0; s < NSYM; s++) {
      Cubie sc; symCubie(&c, &udMats[s], &sc);
      if (sliceCoord(sc.ep) != sliceSym[s][sl] || udOrderOf(sc.ep) != udSymImage(s, sl, uo)) return 0;
    }
  }
  // verify quotient neighbor-set consistency on random states
  for (int trial = 0; trial < 3000; trial++) {
    Cubie c = IDc, tmp;
    for (int k = 0; k < 20; k++) { mulC(&c, &MOVES[rnd32() % 18], &tmp); c = tmp; }
    int sl = sliceCoord(c.ep), uo = udOrderOf(c.ep);
    int idx = canonEdgeIdx(sl, uo);
    int cls = idx / 40320, ruo = idx % 40320;
    int rsl = sliceRepVal[cls];
    int setA[18], setB[18];
    uint32_t pk = unrankEncPacked[uo];
    int8_t ord[8]; for (int i = 0; i < 8; i++) ord[i] = (int8_t)((pk >> (3*i)) & 7);
    uint32_t pk2 = unrankEncPacked[ruo];
    int8_t rord[8]; for (int i = 0; i < 8; i++) rord[i] = (int8_t)((pk2 >> (3*i)) & 7);
    for (int m = 0; m < 18; m++) {
      int8_t nord[8]; for (int i = 0; i < 8; i++) nord[i] = ord[udPermTable[sl][m][i]];
      setA[m] = canonEdgeIdx(sliceMove[sl*18+m], enc8(nord));
      int8_t rnord[8]; for (int i = 0; i < 8; i++) rnord[i] = rord[udPermTable[rsl][m][i]];
      setB[m] = canonEdgeIdx(sliceMove[rsl*18+m], enc8(rnord));
    }
    for (int i = 0; i < 18; i++) for (int j = i + 1; j < 18; j++) {
      if (setA[j] < setA[i]) { int t = setA[i]; setA[i] = setA[j]; setA[j] = t; }
      if (setB[j] < setB[i]) { int t = setB[i]; setB[i] = setB[j]; setB[j] = t; }
    }
    for (int i = 0; i < 18; i++) if (setA[i] != setB[i]) return 0;
  }
  int SZ = NSLICECLASS * 40320;
  for (int i = 0; i < SZ; i++) edgePDB[i] = 255;
  int8_t idp[8] = {0,1,2,3,4,5,6,7};
  edgePDB[canonEdgeIdx(494, enc8(idp))] = 0;
  for (int d = 0; ; d++) {
    int nd = d + 1, any = 0;
    int idx = 0;
    for (int cls = 0; cls < NSLICECLASS; cls++) {
      int sl = sliceRepVal[cls];
      int sb = sl * 18;
      for (int uo = 0; uo < 40320; uo++, idx++) {
        if (edgePDB[idx] != d) continue;
        uint32_t pk = unrankEncPacked[uo];
        for (int m = 0; m < 18; m++) {
          uint32_t npk = 0;
          for (int i = 0; i < 8; i++) npk |= ((pk >> (3 * udPermTable[sl][m][i])) & 7) << (3*i);
          int idx2 = canonEdgeIdx(sliceMove[sb+m], enc8Packed(npk));
          if (edgePDB[idx2] == 255) { edgePDB[idx2] = (uint8_t)nd; any = 1; }
        }
      }
    }
    if (!any) break;
  }
  return 1;
}
static void buildEdgePDB(void) {
  // perm tables: newOrd[i] = oldOrd[perm[i]]
  for (int sl = 0; sl < 495; sl++) {
    int pos[4]; slicePositions(sl, pos);
    int isSlice[12] = {0,0,0,0,0,0,0,0,0,0,0,0};
    for (int k = 0; k < 4; k++) isSlice[pos[k]] = 1;
    int udPos[8], ui = 0;
    int oldIdxOfPos[12];
    for (int i = 0; i < 12; i++) { if (!isSlice[i]) { oldIdxOfPos[i] = ui; udPos[ui++] = i; } else oldIdxOfPos[i] = -1; }
    for (int m = 0; m < 18; m++) {
      int sl2 = sliceMove[sl*18+m];
      int pos2[4]; slicePositions(sl2, pos2);
      int isSlice2[12] = {0,0,0,0,0,0,0,0,0,0,0,0};
      for (int k = 0; k < 4; k++) isSlice2[pos2[k]] = 1;
      int ni = 0;
      for (int i = 0; i < 12; i++) if (!isSlice2[i]) {
        int srcPos = mEp[m*12+i];
        udPermTable[sl][m][ni++] = (uint8_t)oldIdxOfPos[srcPos];
      }
    }
  }
  useEdgeRed = buildEdgePDBReduced();
  if (useEdgeRed) return;
  int SZ = 495 * 40320;
  for (int i = 0; i < SZ; i++) edgePDB[i] = 255;
  { int8_t idp[8] = {0,1,2,3,4,5,6,7}; edgePDB[494 * 40320 + enc8(idp)] = 0; }
  int8_t ord[8], nord[8];
  for (int d = 0; ; d++) {
    int nd = d + 1, any = 0;
    int idx = 0;
    for (int sl = 0; sl < 495; sl++) {
      int sb = sl * 18;
      for (int uo = 0; uo < 40320; uo++, idx++) {
        if (edgePDB[idx] != d) continue;
        { uint32_t pk = unrankEncPacked[uo]; for (int i = 0; i < 8; i++) ord[i] = (int8_t)((pk >> (3*i)) & 7); }
        for (int m = 0; m < 18; m++) {
          for (int i = 0; i < 8; i++) nord[i] = ord[udPermTable[sl][m][i]];
          int idx2 = sliceMove[sb+m] * 40320 + enc8(nord);
          if (edgePDB[idx2] == 255) { edgePDB[idx2] = (uint8_t)nd; any = 1; }
        }
      }
    }
    if (!any) break;
  }
}
static int udOrderOf(const int8_t *ep) {
  int8_t ord[8]; int k = 0;
  for (int i = 0; i < 12; i++) if (ep[i] < 8) ord[k++] = ep[i];
  return enc8(ord);
}
static uint32_t edgeCacheKey[1<<20];
static int8_t edgeCacheVal[1<<20];
static uint8_t edgeCacheUsed[1<<20];
static int edgePDBdist(int slice, int udorder) {
  if (!useEdgeRed) return edgePDB[slice * 40320 + udorder];
  uint32_t key = (uint32_t)(slice * 40320 + udorder);
  uint32_t hsh = (key * 2654435761u) >> 12;
  int idx = (int)(hsh & ((1<<20)-1));
  if (edgeCacheUsed[idx] && edgeCacheKey[idx] == key) return edgeCacheVal[idx];
  int v = edgePDB[canonEdgeIdx(slice, udorder)];
  edgeCacheUsed[idx] = 1; edgeCacheKey[idx] = key; edgeCacheVal[idx] = (int8_t)v;
  return v;
}

// ---------- full-cube IDA* (resumable, PDB heuristic) ----------
static int idaEntryH(int twist, int flip, int slice, int corner, int udorder) {
  int h = pTwistSlice[twist*495+slice];
  int v = pFlipSlice[flip*495+slice]; if (v > h) h = v;
  v = pTwistFlip[twist*2048+flip]; if (v > h) h = v;
  v = cornerPDBdist(corner, twist); if (v > h) h = v;
  v = edgePDBdist(slice, udorder); if (v > h) h = v;
  v = h1Exact(twist, flip, slice, h); if (v > h) h = v;
  return h;
}
static int idaChildH(int twist, int flip, int slice, int corner, int udorder) {
  int h = pTwistSlice[twist*495+slice];
  int v = pFlipSlice[flip*495+slice]; if (v > h) h = v;
  v = pTwistFlip[twist*2048+flip]; if (v > h) h = v;
  v = cornerPDBdist(corner, twist); if (v > h) h = v;
  v = edgePDBdist(slice, udorder); if (v > h) h = v;
  return h;
}
static int slicePermOf(const int8_t *ep) {
  int8_t sp[4]; int k = 0;
  for (int i = 0; i < 12; i++) if (ep[i] >= 8) sp[k++] = (int8_t)(ep[i] - 8);
  int r = 0, mask = 0;
  for (int i = 0; i < 4; i++) { int v = sp[i]; r = r * (4 - i) + v - POP8[mask & ((1 << v) - 1)]; mask |= 1 << v; }
  return r;
}
static void idaInitSearch(Cube *cube, int L) {
  cube->idaL = L; cube->idaStatus = 1; cube->idaStackTop = 0;
  cube->idaStTw[0] = cube->idaTwist0; cube->idaStFl[0] = cube->idaFlip0; cube->idaStSl[0] = cube->idaSlice0;
  cube->idaStCo[0] = cube->idaCorner0; cube->idaStUd[0] = cube->idaUd0;
  for (int i = 0; i < 12; i++) cube->idaStEp[i] = cube->idaEp0[i];
  cube->idaStPrevFace[0] = -1; cube->idaStPrevAxis2[0] = 0; cube->idaStMove[0] = -1;
  cube->idaStEntered[0] = 0; cube->idaStNcand[0] = 0; cube->idaStChildIdx[0] = 0;
}
// returns: 1 found (idaPath/idaL updated via cube fields, path len in *foundLen), 0 slice exhausted, -1 search exhausted (no sol <= L)
static int idaRunSlice(Cube *cube, long long sliceNodes, long long *usedOut, int *foundLen) {
  long long used = 0;
  int L = cube->idaL;
  while (cube->idaStackTop >= 0) {
    int d = cube->idaStackTop;
    if (!cube->idaStEntered[d]) {
      if (used >= sliceNodes) break;
      cube->idaStEntered[d] = 1; used++;
      int twist = cube->idaStTw[d], flip = cube->idaStFl[d], slice = cube->idaStSl[d], corner = cube->idaStCo[d], ud = cube->idaStUd[d];
      int h = idaEntryH(twist, flip, slice, corner, ud);
      if (d + h > L) { cube->idaStackTop--; continue; }
      if (h == 0 && slicePermOf(&cube->idaStEp[d*12]) == 0) {
        for (int i = 1; i <= d; i++) cube->idaPath[i-1] = cube->idaStMove[i];
        *foundLen = d; *usedOut = used;
        return 1;
      }
      if (d >= L) { cube->idaStackTop--; continue; }
      int li = (cube->idaStPrevFace[d] + 1) * 2 + (cube->idaStPrevAxis2[d] ? 1 : 0);
      int tb = twist * 18, fb = flip * 18, sb = slice * 18, cb = corner * 18;
      uint32_t pk = unrankEncPacked[ud];
      int8_t ord[8]; for (int i = 0; i < 8; i++) ord[i] = (int8_t)((pk >> (3*i)) & 7);
      int base = d * 18, ncand = 0;
      for (int mi = 0; mi < moveListLen[li]; mi++) {
        int m = moveLists[li][mi];
        int nt = twistMove[tb+m], nf = flipMove[fb+m], ns = sliceMove[sb+m], nc = cornerMove[cb+m];
        int8_t nord[8]; for (int i = 0; i < 8; i++) nord[i] = ord[udPermTable[slice][m][i]];
        int nud = enc8(nord);
        int ch = idaChildH(nt, nf, ns, nc, nud);
        if (d + 1 + ch > L) continue;
        int j = ncand;
        while (j > 0 && cube->idaCandH[base+j-1] > ch) {
          cube->idaCandM[base+j] = cube->idaCandM[base+j-1]; cube->idaCandH[base+j] = cube->idaCandH[base+j-1];
          cube->idaCandTw[base+j] = cube->idaCandTw[base+j-1]; cube->idaCandFl[base+j] = cube->idaCandFl[base+j-1];
          cube->idaCandSl[base+j] = cube->idaCandSl[base+j-1]; cube->idaCandCo[base+j] = cube->idaCandCo[base+j-1];
          cube->idaCandUd[base+j] = cube->idaCandUd[base+j-1];
          j--;
        }
        cube->idaCandM[base+j] = (int8_t)m; cube->idaCandH[base+j] = (int8_t)ch;
        cube->idaCandTw[base+j] = (uint16_t)nt; cube->idaCandFl[base+j] = (uint16_t)nf;
        cube->idaCandSl[base+j] = (uint16_t)ns; cube->idaCandCo[base+j] = (uint16_t)nc;
        cube->idaCandUd[base+j] = (uint16_t)nud;
        ncand++;
      }
      cube->idaStNcand[d] = (int8_t)ncand; cube->idaStChildIdx[d] = 0;
    }
    if (cube->idaStChildIdx[d] < cube->idaStNcand[d]) {
      int ci2 = cube->idaStChildIdx[d]++;
      int base = d * 18 + ci2;
      int m = cube->idaCandM[base];
      int nd = d + 1;
      cube->idaStTw[nd] = cube->idaCandTw[base]; cube->idaStFl[nd] = cube->idaCandFl[base];
      cube->idaStSl[nd] = cube->idaCandSl[base]; cube->idaStCo[nd] = cube->idaCandCo[base];
      cube->idaStUd[nd] = cube->idaCandUd[base];
      for (int i = 0; i < 12; i++) cube->idaStEp[nd*12+i] = cube->idaStEp[d*12 + mEp[m*12+i]];
      cube->idaStPrevFace[nd] = faceOf[m];
      cube->idaStPrevAxis2[nd] = (cube->idaStPrevFace[d] >= 0 && axisOf[m] == cube->idaStPrevFace[d] % 3) ? 1 : 0;
      cube->idaStMove[nd] = (int8_t)m; cube->idaStEntered[nd] = 0; cube->idaStNcand[nd] = 0; cube->idaStChildIdx[nd] = 0;
      cube->idaStackTop = nd;
    } else {
      cube->idaStackTop--;
    }
  }
  *usedOut = used;
  if (cube->idaStackTop < 0) return -1;
  return 0;
}
static int idaSlice(Cube *cube, long long slice) {
  if (cube->idaStatus == 2) return 1;
  if (cube->bestLen - 1 < cube->idaLB) { cube->idaStatus = 2; return 1; }
  if (cube->idaStatus == 0) idaInitSearch(cube, cube->bestLen - 1);
  long long b = slice;
  long long remain = TOTAL_CAP_G - totalNodes;
  if (b > remain) b = remain;
  if (b <= 0) return 0;
  long long used = 0; int foundLen = -1;
  int res = idaRunSlice(cube, b, &used, &foundLen);
  totalNodes += used;
  if (res == 1) {
    if (foundLen < cube->bestLen) {
      cube->bestLen = foundLen; cube->bestMoveLen = foundLen;
      for (int i = 0; i < foundLen; i++) cube->bestMoves[i] = cube->idaPath[i];
    }
    cube->idaStatus = 0; // re-init at new best-1 next slice
  } else if (res == -1) {
    cube->idaStatus = 2; // proven: no solution <= bestLen-1
  }
  return totalNodes < TOTAL_CAP_G;
}

#ifdef NATIVE_TEST
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
int main(int argc, char **argv) {
  // argv[1]=inputDir argv[2]=outputDir argv[3]=totalCap
  const char *inDir = argv[1], *outDir = argv[2];
  long long cap = argc > 3 ? atoll(argv[3]) : 100000000LL;
  clock_t t0 = clock();
  initSolver();
  clock_t t1 = clock();
  fprintf(stderr, "init %.2fs useReduced=%d NT=%d\n", (double)(t1-t0)/CLOCKS_PER_SEC, getUseReduced(), NTWISTCLASS);
  for (int ci = 0; ci < 10; ci++) {
    char path[512]; snprintf(path, sizeof(path), "%s/i%03d/cube.txt", inDir, ci+1);
    FILE *f = fopen(path, "r"); if (!f) { fprintf(stderr, "cannot open %s\n", path); return 1; }
    char buf[128]; if (!fgets(buf, sizeof(buf), f)) return 1; fclose(f);
    for (int i = 0; i < 54; i++) inputBuf[ci*64+i] = buf[i];
  }
  if (argc > 5 && argv[5][0] == 'e') {
    // experiment: per-orient isolated cap13/14/15 completions for cube argv[4]
    int ci = atoi(argv[4]) - 1;
    long long cap15budget = argc > 6 ? atoll(argv[6]) : 120000000LL;
    TOTAL_CAP_G = 4000000000LL; totalNodes = 0; memoClear(); excMemoClear(); sandMemoClear();
    setupCubes();
    Cube *cube = &cubes[ci];
    curPhase = "EXP";
    for (int oi = 0; oi < 6; oi++) runSlice(&cube->orients[oi], 11, 4000000LL);
    for (int oi = 0; oi < 6; oi++) { while (cube->orients[oi].doneCap < 12) runSlice(&cube->orients[oi], 12, 4000000LL); }
    int B12 = cube->bestLen;
    fprintf(stderr, "EXP cube %d B12=%d nodesAB=%lld\n", ci+1, B12, totalNodes);
    for (int oi = 0; oi < 6; oi++) {
      Orient *o = &cube->orients[oi];
      fprintf(stderr, "EXP c%d o%d B12feat lb12=%d bestEst=%d sand=%d base12=%lld oBest=%d lb=%d\n", ci+1, oi, o->lb12, o->bestEst, o->sandEst, o->base12, o->bestLen, o->lb);
    }
    for (int oi = 0; oi < 6; oi++) {
      Orient *o = &cube->orients[oi];
      cube->bestLen = B12; cube->bestMoveLen = 0; o->bestLen = 99;
      long long n0 = totalNodes;
      while (o->doneCap < 13) runSlice(o, 13, 4000000LL);
      int oB13 = o->bestLen;
      fprintf(stderr, "EXP c%d o%d cap13 cost=%lld oBest=%d lb13=%d live13=%d bestEst=%d sand=%d\n", ci+1, oi, totalNodes-n0, oB13, o->lb13, o->live13, o->bestEst, o->sandEst);
      cube->bestLen = B12 < oB13 ? B12 : oB13; cube->bestMoveLen = 0; o->bestLen = oB13;
      n0 = totalNodes;
      while (o->doneCap < 14) runSlice(o, 14, 4000000LL);
      int oB14 = o->bestLen;
      fprintf(stderr, "EXP c%d o%d cap14 cost=%lld oBest=%d lb14=%d live14=%d bestEst=%d sand=%d\n", ci+1, oi, totalNodes-n0, oB14, o->lb14, o->live14, o->bestEst, o->sandEst);
      int curB = B12 < oB14 ? B12 : oB14;
      if (curB > B12 - 2 || o->lb14 < curB) {
        cube->bestLen = curB; cube->bestMoveLen = 0; o->bestLen = oB14;
        n0 = totalNodes;
        while (o->doneCap < 15 && totalNodes - n0 < cap15budget) runSlice(o, 15, 4000000LL);
        fprintf(stderr, "EXP c%d o%d cap15 cost=%lld oBest=%d doneCap=%d lb14=%d live14=%d\n", ci+1, oi, totalNodes-n0, o->bestLen, o->doneCap, o->lb14, o->live14);
      }
    }
    return 0;
  }
  if (argc > 5) {
    int ci = atoi(argv[4]) - 1; int L = atoi(argv[5]); long long ncap = argc > 6 ? atoll(argv[6]) : 500000000LL;
    if (L == 0) {
      // single-cube deep test: relaxed excursion gates, completions per cap
      excGateCap = 99; excLbSlack = 1; excBudgetPer = 3000;
      TOTAL_CAP_G = ncap; totalNodes = 0; memoClear(); excMemoClear();
      setupCubes();
      Cube *cube = &cubes[ci];
      clock_t ta = clock();
      for (int oi = 0; oi < 6; oi++) runSlice(&cube->orients[oi], 11, 4000000LL);
      fprintf(stderr, "cube %d after cap11 nodes=%lld best=%d\n", ci+1, totalNodes, cube->bestLen);
      for (int oi = 0; oi < 6; oi++) { while (cube->orients[oi].doneCap < 12 && totalNodes < ncap) runSlice(&cube->orients[oi], 12, 4000000LL); }
      fprintf(stderr, "cube %d after cap12all nodes=%lld best=%d sandCalls=%lld finds=%lld applied=%lld sandNodes=%lld\n", ci+1, totalNodes, cube->bestLen, sandCalls, sandFinds, sandApplied, sandSearchNodes);
      for (int oi = 0; oi < 6; oi++) { while (cube->orients[oi].doneCap < 13 && totalNodes < ncap) runSlice(&cube->orients[oi], 13, 4000000LL); }
      fprintf(stderr, "cube %d after cap13 nodes=%lld best=%d\n", ci+1, totalNodes, cube->bestLen);
      { Orient *oo[6]; sortOrients(cube, oo); while (oo[0]->doneCap < 14 && totalNodes < ncap) runSlice(oo[0], 14, 4000000LL); }
      fprintf(stderr, "cube %d after cap14 nodes=%lld best=%d\n", ci+1, totalNodes, cube->bestLen);
      for (int oi = 0; oi < 6; oi++) {
        Orient *o = &cube->orients[oi];
        long long sn = totalNodes;
        while (o->doneCap < 14 && totalNodes < ncap) runSlice(o, 14, 4000000LL);
        fprintf(stderr, "  orient %d inv=%d faceMap=%d%d%d%d%d%d doneCap=%d nodesUsed=%lld orientBest=%d cubeBest=%d\n", oi, o->inverted, o->faceMap[0], o->faceMap[1], o->faceMap[2], o->faceMap[3], o->faceMap[4], o->faceMap[5], o->doneCap, totalNodes - sn, o->bestLen, cube->bestLen);
      }
      clock_t tb2 = clock();
      fprintf(stderr, "cube %d after cap14b nodes=%lld best=%d time %.2fs\n", ci+1, totalNodes, cube->bestLen, (double)(tb2-ta)/CLOCKS_PER_SEC);
      if (cube->bestMoveLen > 0) { const char *NAMES2[6] = {"U","R","F","D","L","B"}; for (int i = 0; i < cube->bestMoveLen; i++) fprintf(stderr, "%s%s ", NAMES2[cube->bestMoves[i]/3], (cube->bestMoves[i]%3)==0?"":(cube->bestMoves[i]%3)==1?"2":"'"); fprintf(stderr, "\n"); }
      return 0;
    }
    // run two-phase quickly for upper bound context: use solveAll with small cap first? Direct IDA test:
    Cube *cube = &cubes[ci];
    cube->idx = ci; cube->bestLen = L + 1; cube->bestMoveLen = 0;
    char fl[55]; for (int i = 0; i < 54; i++) fl[i] = inputBuf[ci*64+i]; fl[54] = 0;
    Cubie c; parseFacelets(fl, &c);
    cube->idaTwist0 = twistCoord(c.co); cube->idaFlip0 = flipCoord(c.eo); cube->idaSlice0 = sliceCoord(c.ep); cube->idaCorner0 = cornerCoord(c.cp);
    for (int i = 0; i < 12; i++) cube->idaEp0[i] = c.ep[i];
    cube->idaUd0 = udOrderOf(c.ep);
    cube->idaLB = idaEntryH(cube->idaTwist0, cube->idaFlip0, cube->idaSlice0, cube->idaCorner0, cube->idaUd0);
    fprintf(stderr, "cube %d LB=%d cornerPDB=%d edgePDB=%d h1=%d\n", ci+1, cube->idaLB, cornerPDBdist(cube->idaCorner0, cube->idaTwist0), edgePDBdist(cube->idaSlice0, cube->idaUd0), h1Exact(cube->idaTwist0, cube->idaFlip0, cube->idaSlice0, 0));
    TOTAL_CAP_G = ncap; totalNodes = 0; cube->idaStatus = 0;
    clock_t ta = clock();
    int cont = 1;
    while (cont && cube->idaStatus != 2 && totalNodes < ncap) cont = idaSlice(cube, 10000000LL);
    clock_t tb2 = clock();
    double el = (double)(tb2-ta)/CLOCKS_PER_SEC;
    fprintf(stderr, "IDA L=%d bestLen=%d status=%d nodes=%lld time %.2fs nps=%.0f\n", L, cube->bestLen, cube->idaStatus, totalNodes, el, totalNodes/el);
    if (cube->bestMoveLen > 0) { const char *NAMES2[6] = {"U","R","F","D","L","B"}; for (int i = 0; i < cube->bestMoveLen; i++) fprintf(stderr, "%s%s ", NAMES2[cube->bestMoves[i]/3], (cube->bestMoves[i]%3)==0?"":(cube->bestMoves[i]%3)==1?"2":"'"); fprintf(stderr, "\n"); }
    return 0;
  }
  solveAll(cap);
  clock_t t2 = clock();
  fprintf(stderr, "solve %.2fs nodes=%lld\n", (double)(t2-t1)/CLOCKS_PER_SEC, getNodes());
  const char *NAMES[6] = {"U","R","F","D","L","B"};
  for (int ci = 0; ci < 10; ci++) {
    char dir[512]; snprintf(dir, sizeof(dir), "%s/i%03d", outDir, ci+1);
    char cmd[1024]; snprintf(cmd, sizeof(cmd), "mkdir -p %s", dir); system(cmd);
    char path[512]; snprintf(path, sizeof(path), "%s/solution.txt", dir);
    FILE *f = fopen(path, "w");
    int n = outputBuf[ci*64];
    fprintf(stderr, "cube %d moves %d\n", ci+1, n);
    for (int i = 0; i < n; i++) { int m = outputBuf[ci*64+1+i]; fprintf(f, "%s%s%s", NAMES[m/3], (m%3)==0?"":(m%3)==1?"2":"'", i+1<n?" ":""); }
    fprintf(f, "\n"); fclose(f);
  }
  return 0;
}
#endif

