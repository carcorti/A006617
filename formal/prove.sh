#!/usr/bin/env bash
# Build the modular and combined proofs without changing the source tree.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp tool.txt "$work/lean-toolchain"
cp *.lean axioms.log "$work/"
cd "$work"
export LEAN_PATH="$PWD"
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.36.0,'* && $version == *'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'* ]]
echo 'import Std' > Proof.lean
for m in Base Fifteen Fiber Seven Upper Witness Meaning A006617 Square; do
    echo "-- $m.lean" >> Proof.lean
    sed '1{/^import /d;}' "$m.lean" >> Proof.lean
    lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee -a modules.log
done
cmp axioms.log modules.log
echo 'f91ca47b73a2059fda5b27e0679ceda4ec027cfaa5a636c13018e61386b1e526  Proof.lean' | sha256sum -c -
lean -DwarningAsError=true Proof.lean > joined.log
cmp axioms.log joined.log
ulimit -s 65536
"$(lean --print-prefix)/bin/leanchecker" --fresh -v Square
echo 'PASS: modular and combined proofs, 12 axiom reports, fresh replay including imports'
