# Manuscript map

[Home](README.md) · [Proof sources](lean/README.md) · [Versions](history.md)

## Family 001

**Probability · [Gaussian Width Bounds for Independent Columns](preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/README.md)**

Compare the random columns with perpendicular vectors of the same observed lengths. This removes the effect of the individual lengths. For independent, centered columns with subgaussian projections, the paper bounds the expected worst change in length on a fixed bounded set by its absolute Gaussian complexity times the projection bound and a universal constant.

The comparison uses the lengths in the same realization, not their expectations. This is the distinction in [Plan and Vershynin, Conjecture 6.1](https://arxiv.org/pdf/2502.16827v2#page=17).

[Manuscript](preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/paper.pdf) · [Proof outline](reasoning_traces/independent-columns.md) · [Lean statement](lean/IndependentColumns/HD001/Main.lean)

## Family 002

**Frames · [Nonproduct Complex Equiangular Tight Frames](preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/README.md)**

The paper constructs complex equiangular tight frames with twice as many vectors as the dimension. In the stated family of prime-power dimensions, translates of two vectors give the frame. Even after permuting and rephasing its vectors, the Gram matrix fails the nontrivial block-product test in the paper.

For dimensions given by the product of two prime powers congruent to three modulo four, the larger order must exceed an absolute threshold. The construction does not assert such a frame in every dimension.

[Manuscript](preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/paper.pdf) · [Proof outline](reasoning_traces/nonproduct-frames.md) · [Lean statement](lean/NonproductFrames/Powers.lean)
