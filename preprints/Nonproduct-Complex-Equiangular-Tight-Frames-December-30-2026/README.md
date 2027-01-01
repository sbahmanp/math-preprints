# [Nonproduct Complex Equiangular Tight Frames](paper.pdf)

**Saeid Bahmanpour · December 30, 2026** · 41 pages

Can a collection of equally spaced complex lines have a simple symmetry without coming from a product construction?

The paper constructs complex equiangular tight frames with twice as many vectors as the dimension. In the stated family of prime-power dimensions, translates of two vectors give the frame. Even after permuting and rephasing its vectors, the Gram matrix fails the nontrivial block-product test in the paper.

The nonproduct conclusion concerns exact factorization in the specified sense, not a uniform lower bound on distance from all products.

[Paper](paper.pdf) · [Source](build/source/main.tex) · [Proof outline](../../reasoning_traces/nonproduct-frames.md) · [Lean and scope](../../lean/NonproductFrames/README.md)

## Building the manuscript

With a full TeX Live installation, open `build/source/` and run `pdflatex -no-shell-escape -halt-on-error main.tex` until references stabilize. The figures are included. The checksums in the repository identify the distributed PDFs, not every local rebuild.

## Citation

```bibtex
@misc{Bahmanpour2026NonproductFrames,
  author = {Bahmanpour, Saeid},
  title = {{Nonproduct Complex Equiangular Tight Frames}},
  year = {2026},
  note = {Preprint, 30 December},
  url = {https://github.com/sbahmanp/math-preprints/blob/main/preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/paper.pdf}
}
```

Saeid Bahmanpour directed this project. AI agents (ChatGPT and Codex) generated the proofs and manuscripts and assisted with formalization and automated checks. The Lean 4 sources cover the specified core statements, not every passage or consequence. These are preprints, not peer-reviewed articles.
