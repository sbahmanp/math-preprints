# Nonproduct frames

[Paper](../../preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/paper.pdf) · [Prime-power construction](Powers.lean) · [Product obstruction](NoProduct.lean) · [Rigidity](Rigidity.lean)

The formal sources cover the construction and the structural obstructions used in the paper. They retain the module names of the original formalization. Their numbering is not a one-to-one index to the manuscript. A quantitative separation from every nontrivial product is not claimed.

## Reproduction

Use [Lean 4.25.0](lean-toolchain). The [Lake project](lakefile.toml) specifies Mathlib commit `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33` and lists the 162 roots. From this directory in a clean checkout:

```bash
lake update
lake exe cache get
lake build SkewPairs
```

Read the exact hypotheses in [Powers.lean](Powers.lean) and [Uniform.lean](Uniform.lean) when using the existence result.
