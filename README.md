# Rocq formalisations in geometric measure theory

These libraries formalise results in geometric measure theory and elliptic partial differential equations. The H-system theorem uses the anisotropic Michael–Simon inequality to prove local boundedness of weak solutions whose distortion is bounded where the solution is large.

## Interactive atlases

- [Open the geometric measure theory atlas](https://sk197876.github.io/math/atlas/)
- [Open the anisotropic Michael–Simon atlas](https://sk197876.github.io/math/DPGPR2026/atlas/)
- [Open the H-system atlas](https://sk197876.github.io/math/Kolasinski2026hsys/atlas/)

## Libraries

| Library | Source and coverage |
| --- | --- |
| [Federer1969](Federer1969/README.md) | Herbert Federer, *Geometric Measure Theory*. The [section guides](Federer1969/docs/toc.md) record the scope, corrections and omissions for each item. |
| [Allard1972](Allard1972/README.md) | William K. Allard, *On the first variation of a varifold*. |
| [DPDRG2018](DPDRG2018/README.md) | De Philippis, De Rosa and Ghiraldin, *Rectifiability of varifolds with locally bounded first variation with respect to anisotropic surface energies*, Appendix A. |
| [DPGPR2026](DPGPR2026/README.md) | De Philippis, Gennaioli, Pigati and Rindler, Theorem 1.1 for rectifiable sets and Theorem 1.6, the anisotropic Michael–Simon inequality. |
| [GT2001](GT2001/README.md) | Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*. |
| [Giusti2003](Giusti2003/README.md) | Enrico Giusti, *Direct Methods in the Calculus of Variations*. |
| [Hajlasz2000](Hajlasz2000/README.md) | Piotr Hajłasz, *Sobolev mappings, co-area formula and related topics*, Theorem 12. |
| [Giaquinta1998](Giaquinta1998/README.md) | Giaquinta, Modica and Souček, *Cartesian Currents in the Calculus of Variations*, volume II, chapter 2, section 4.3, Lemma 1. |
| [Kolasinski2026hsys](Kolasinski2026hsys/README.md) | Sławomir Kolasiński, *Regularity for H-systems of bounded distortion*, Theorem 4.7. |

The statement accounts explain the Rocq declarations used by [the anisotropic Michael–Simon inequality](DPGPR2026/blueprint/dgpr_theorem_1_6_statement.pdf) and [the H-system theorem](Kolasinski2026hsys/blueprint/hsys_theorem_4_7_statement.pdf). Open either project's `atlas/index.html` in a browser to explore its dependencies offline.

## Building the libraries

Use GNU Make, Python 3.11 or later and Rocq 9.1 with the [listed MathComp and companion packages](Federer1969/docs/toolchain.txt) available in the active environment. From the repository root, run `make` to compile all nine libraries, or name a project to build it and its prerequisites. For example, `make DPGPR2026` builds the anisotropic Michael–Simon inequality. After building, `make -C Kolasinski2026hsys check` checks the H-system library with the Rocq kernel and `make -C Kolasinski2026hsys audit` prints its theorem assumptions.
