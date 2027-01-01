# Why equal angles do not identify a product

[Manuscript](../preprints/Nonproduct-Complex-Equiangular-Tight-Frames-December-30-2026/paper.pdf) · [Formal statements](../lean/NonproductFrames/README.md)

An equiangular tight frame spreads measurement directions evenly. Every pair of distinct unit vectors has the same absolute inner product. That single number cannot distinguish two arrangements with the same dimensions and number of vectors.

In the complex setting, the phase carries information that the absolute value discards. Let $G$ be the Gram matrix. Follow a triangle of indices and multiply

$$
G_{ij}G_{jk}G_{ki}.
$$

If each vector is multiplied by its own complex phase, every phase in this product cancels with its conjugate. A common unitary transformation also leaves the product unchanged. Relabeling the vectors simply relabels the triangles.

The paper studies structural constraints on these phases and related configurations. The constructed examples violate the required patterns for the product forms considered in the paper. This is a statement about exact equivalence. A uniform lower bound on distance from every allowed product would require more. The comparison must exclude a trivial one-part split.
