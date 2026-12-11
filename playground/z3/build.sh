#!/bin/bash
# z3 4.12.1 to WebAssembly, single-threaded, driven by text (z3_text.c). Log: build.log, one line per stage.
# Run where it was first run: emsdk in C:/outils/emsdk (emsdk install latest), the sources of the tag
# z3-4.12.1 in C:/outils/z3src with z3-4.12.1-wasm.patch applied (four latent errors that a recent
# clang refuses, and no timer thread: the resource limit Quod sets bounds each query).
L=/c/outils/z3wasm/build.log
cd /c/outils/emsdk && source ./emsdk_env.sh > /dev/null 2>&1
NINJA="C:/Program Files/Microsoft Visual Studio/18/Community/Common7/IDE/CommonExtensions/Microsoft/CMake/Ninja/ninja.exe"
B=/c/outils/z3wasm/build
echo "$(date +%T) configure" > $L
mkdir -p $B && cd $B
emcmake cmake /c/outils/z3src/z3-z3-4.12.1 -G Ninja -DCMAKE_MAKE_PROGRAM="$NINJA" -DCMAKE_BUILD_TYPE=Release -DCMAKE_POLICY_VERSION_MINIMUM=3.5 \
  -DZ3_SINGLE_THREADED=ON -DZ3_BUILD_LIBZ3_SHARED=OFF -DZ3_BUILD_EXECUTABLE=OFF -DZ3_BUILD_TEST_EXECUTABLES=OFF \
  -DZ3_ENABLE_EXAMPLE_TARGETS=OFF -DZ3_USE_LIB_GMP=OFF -DZ3_BUILD_PYTHON_BINDINGS=OFF \
  -DCMAKE_CXX_FLAGS="-fwasm-exceptions" -DCMAKE_C_FLAGS="-fwasm-exceptions" > configure.log 2>&1 || { echo "$(date +%T) configure FAILED" >> $L; tail -20 configure.log >> $L; exit 1; }
echo "$(date +%T) compile libz3.a" >> $L
"$NINJA" libz3 > ninja.log 2>&1 || { echo "$(date +%T) compile FAILED" >> $L; grep -m5 -B2 -A8 "error" ninja.log >> $L; exit 1; }
ls -la libz3.a >> $L
echo "$(date +%T) link z3.js/z3.wasm" >> $L
em++ /c/outils/z3wasm/z3_text.c libz3.a -O3 -fwasm-exceptions -I /c/outils/z3src/z3-z3-4.12.1/src/api \
  -sMODULARIZE=1 -sEXPORT_NAME=initZ3 -sENVIRONMENT=web,worker -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=64MB -sSTACK_SIZE=16MB \
  -sEXPORTED_FUNCTIONS=_z3_eval,_z3_reset,_z3_buffer -sEXPORTED_RUNTIME_METHODS=UTF8ToString,HEAPU8 \
  -o /c/outils/z3wasm/z3.js > link.log 2>&1 || { echo "$(date +%T) link FAILED" >> $L; tail -20 link.log >> $L; exit 1; }
ls -la /c/outils/z3wasm/z3.js /c/outils/z3wasm/z3.wasm >> $L
echo "$(date +%T) done" >> $L
