#!/bin/bash
# Check the complete proof, then check that changing any of three parts
# of the independent statement causes a comparison failure.
set -euo pipefail
cd "$(dirname "$0")"
packages=$(cd "${LEAN_PACKAGE_DIR:-.lake/packages}" && pwd)
export PATH="$HOME/.elan/toolchains/$(sed 's|/|--|;s|:|---|' lean-toolchain)/bin:$PATH"
[ -f .out/Half/Audit.olean ] || { echo "FAIL: run check.sh first"; exit 1; }
lib=
for d in "$packages"/*/; do lib="${lib:+$lib:}${d}.lake/build/lib/lean"; done
out=.out/second
mkdir -p "$out"
theorem=Halfspace.weight_ge_63
export_challenge() {
  local name=$1
  LEAN_PATH="$lib" lean -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -o "$out/$name/Challenge.olean" "$out/$name/Challenge.lean" > "$out/$name/compile.log"
  LEAN_PATH="$PWD/$out/$name:$lib" leanexport Challenge -- "$theorem" > "$out/$name.ndjson"
}
mkdir -p "$out/original"
cp Challenge.lean "$out/original/Challenge.lean"
export_challenge original
LEAN_PATH="$PWD/.out:$lib" leanexport Half.Audit -- "$theorem" > "$out/proof.ndjson"
cat > "$out/nanoda.json" <<JSON
{"export_file_path":"$PWD/$out/proof.ndjson","use_stdin":false,
 "permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "num_threads":${JOBS:-2}}
JSON
con-leche --jobs="${JOBS:-2}" --compare "$out/original.ndjson" "$out/proof.ndjson" 2>&1 | tee "$out/verification.log"
grep -qF "theorem $theorem justified by the solution" "$out/verification.log"
nanoda_bin "$out/nanoda.json"
echo "nanoda accepts"

# Only these negative comparisons reuse the checked solution in trusted mode.
for name in bound mean tie; do
  mkdir -p "$out/$name"
  case "$name" in
    bound) sed 's|63 / 100 ≤|13 / 20 ≤|' Challenge.lean ;;
    mean) sed 's| + ∑ i, (Ex fun x => f x [*] sg (x i)) [^ ] 2 :=| :=|' Challenge.lean ;;
    tie) sed 's|b = 1 ∨ b = -1|b = 1 ∨ b = 0|' Challenge.lean ;;
  esac > "$out/$name/Challenge.lean"
  if cmp -s Challenge.lean "$out/$name/Challenge.lean"; then
    echo "FAIL: $name control unchanged"; exit 1
  fi
  export_challenge "$name"
  if con-leche --trusted --jobs="${JOBS:-2}" --compare "$out/$name.ndjson" "$out/proof.ndjson" > "$out/$name.log" 2>&1; then
    echo "FAIL: $name control accepted"; exit 1
  fi
  grep -F "axiom $theorem is not justified" "$out/$name.log" || { cat "$out/$name.log"; exit 1; }
  echo "$name control refused"
done
rm -rf "$out"
echo "OK: both independent kernels accepted $theorem and all three controls were refused"
