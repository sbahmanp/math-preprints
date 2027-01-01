# Mathematics preprints

**Saeid Bahmanpour** · High-dimensional probability and frame theory

[Contents](CONTENTS.md) · [Formal proofs](lean/README.md) · [Version history](history.md)

## [Gaussian Width Bounds for Independent Columns](preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/paper.pdf)

If a random matrix has columns of different lengths, how much of the distortion comes from their directions?

Compare the random columns with perpendicular vectors of the same observed lengths. This removes the effect of the individual lengths. For independent, centered columns with subgaussian projections, the paper bounds the expected worst change in length on a fixed bounded set by its absolute Gaussian complexity times the projection bound and a universal constant.

[Read the paper · 42 pages](preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/paper.pdf) · [LaTeX](preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/build/source/) · [Lean 4](lean/IndependentColumns/) · [Citation](preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/README.md#citation)

## [Nonproduct Complex Equiangular Tight Frames](preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/paper.pdf)

Can a collection of equally spaced complex lines have a simple symmetry without coming from a product construction?

The paper constructs complex equiangular tight frames with twice as many vectors as the dimension. In the stated family of prime-power dimensions, translates of two vectors give the frame. Even after permuting and rephasing its vectors, the Gram matrix fails the nontrivial block-product test in the paper.

[Read the paper · 41 pages](preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/paper.pdf) · [LaTeX](preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/build/source/) · [Lean 4](lean/NonproductFrames/) · [Citation](preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/README.md#citation)

## About this work

Saeid Bahmanpour directed this project. AI agents (ChatGPT and Codex) generated the proofs and manuscripts and assisted with formalization and automated checks. The Lean 4 sources cover the specified core statements, not every passage or consequence. These are preprints, not peer-reviewed articles.

The collection includes source files so that readers can follow the arguments and build on the results. The seven files in [FoML/ToMathlib](lean/IndependentColumns/FoML/ToMathlib/) come from [AutoRes](https://github.com/auto-res/lean-rademacher/tree/db9f18714b0b9934553c37db1b41250462dc7faa/FoML/ToMathlib) and retain their [MIT license](lean/IndependentColumns/FoML/LICENSE).
