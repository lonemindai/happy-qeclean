#!/bin/bash
# lean_ro.sh TREE FILE LOG : elaborate FILE against TREE's built oleans, read-only (lean without -o), memory-capped
export PATH=$HOME/.elan/toolchains/${TOOLCHAIN:-leanprover--lean4---v4.36.0-rc2}/bin:$PATH
cd $1 || exit 99
LP=$(lake env printenv LEAN_PATH)
{ date -Is; echo "TREE $1 FILE $2"; LEAN_PATH=$LP systemd-run --user --scope --quiet -p MemoryMax=9000M -p MemorySwapMax=1G nice -n 10 /usr/bin/time -v lean "$2"; echo "EXIT=$?"; date -Is; } > "$3" 2>&1
