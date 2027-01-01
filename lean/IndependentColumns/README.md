# Gaussian width bounds

[Paper](../../preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/paper.pdf) · [Main theorem](HD001/Main.lean) · [Arbitrary sets](HD001/AllSets.lean) · [Normalized tail](HD001/Oscillation.lean)

Start at `HD001.planVershynin_certified`. In particular, the reference diagonal uses realized column lengths. The formal claims cover the core expectation comparison and the normalized probability statement. Explanatory examples and further applications are not additional certified theorems.

## Reproduction

Use the [pinned Lean 4.32.0 toolchain](lean-toolchain) and [Mathlib revision 81a5d257](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997). [PACKAGES.txt](PACKAGES.txt) records the dependency revisions. Use a clean Mathlib checkout with its pinned packages and the modules in [MATHLIB_TARGETS.txt](MATHLIB_TARGETS.txt) built. Set `MATHLIB4` to the absolute path of that checkout.

From this directory, using Bash on Linux, compile the modules in dependency order. The last module runs the audit. Use a fresh output directory for each check.

```bash
set -eu
: "${MATHLIB4:?Set MATHLIB4 to the pinned Mathlib directory}"
out=$(mktemp -d)
export LEAN_PATH="$out"
while read -r pkg rev; do
  export LEAN_PATH="$LEAN_PATH:$MATHLIB4/.lake/packages/$pkg/.lake/build/lib/lean"
done < PACKAGES.txt
export LEAN_PATH="$LEAN_PATH:$MATHLIB4/.lake/build/lib/lean"
while read -r name; do
  mod=${name//.//}
  mkdir -p "$out/$(dirname "$mod")"
  lean --trust=0 -j 1 -o "$out/$mod.olean" "$mod.lean"
done < MODULES.txt
leanchecker --verbose --fresh HD001.AllSets
```

The seven modules in [FoML/ToMathlib](FoML/ToMathlib/) are from [AutoRes, lean-rademacher](https://github.com/auto-res/lean-rademacher/tree/db9f18714b0b9934553c37db1b41250462dc7faa/FoML/ToMathlib). Their [MIT license](FoML/LICENSE) is included.
