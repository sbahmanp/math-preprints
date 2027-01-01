# [Gaussian Width Bounds for Independent Columns](paper.pdf)

**Saeid Bahmanpour · December 30, 2026** · 42 pages

If a random matrix has columns of different lengths, how much of the distortion comes from their directions?

Compare the random columns with perpendicular vectors of the same observed lengths. This removes the effect of the individual lengths. For independent, centered columns with subgaussian projections, the paper bounds the expected worst change in length on a fixed bounded set by its absolute Gaussian complexity times the projection bound and a universal constant.

The comparison allows the length of each column to depend on its direction. It addresses [Conjecture 6.1 of Plan and Vershynin](https://arxiv.org/pdf/2502.16827v2#page=17).

[Paper](paper.pdf) · [Source](build/source/main.tex) · [Proof outline](../../reasoning_traces/independent-columns.md) · [Lean and scope](../../lean/IndependentColumns/README.md)

## Building the manuscript

With a full TeX Live installation, open `build/source/` and run `pdflatex -no-shell-escape -halt-on-error main.tex` until references stabilize. The figures are included. The checksums in the repository identify the distributed PDFs, not every local rebuild.

## Citation

```bibtex
@misc{Bahmanpour2026IndependentColumns,
  author = {Bahmanpour, Saeid},
  title = {{Gaussian Width Bounds for Independent Columns}},
  year = {2026},
  note = {Preprint, 30 December},
  url = {https://github.com/sbahmanp/math-preprints/blob/main/preprints/Gaussian-Width-Bounds-for-Independent-Columns-December-30-2026/paper.pdf}
}
```

Saeid Bahmanpour directed this project. AI agents (ChatGPT and Codex) generated the proofs and manuscripts and assisted with formalization and automated checks. The Lean 4 sources cover the specified core statements, not every passage or consequence. These are preprints, not peer-reviewed articles.
