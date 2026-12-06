#!/bin/sh
# Rebuild solver.wasm from solver.c, then brotli-pack it for embedding
# in ../main.ts (the WASM_BR_B64 payload). Either toolchain works:
#   clang --target=wasm32 -O3 -nostdlib -Wl,--no-entry -Wl,--export-all \
#     -Wl,--initial-memory=536870912 -o solver.wasm solver.c
# or, as shipped (zig 0.13):
zig cc --target=wasm32-freestanding -O3 -nostdlib -c -o solver.o solver.c
zig cc --target=wasm32-freestanding -O3 -nostdlib -Wl,--no-entry \
  -Wl,--export=solveAll -Wl,--export=initSolver -Wl,--export=getInputPtr \
  -Wl,--export=getOutputPtr -Wl,--export=getNodes -Wl,--export=getUseReduced \
  -Wl,--export-memory -Wl,--strip-all -o solver.wasm solver.o
node -e "const z=require('node:zlib'),fs=require('node:fs');const w=fs.readFileSync('solver.wasm');fs.writeFileSync('solver.wasm.br',z.brotliCompressSync(w,{params:{[z.constants.BROTLI_PARAM_QUALITY]:11}}));"
