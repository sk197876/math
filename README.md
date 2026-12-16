# Rocq formalisations in geometric measure theory

These libraries formalise results in geometric measure theory and elliptic partial differential equations. The H-system theorem uses the anisotropic Michael–Simon inequality to prove local boundedness of weak solutions whose distortion is bounded where the solution is large. Two further libraries formalise the main theorems of Kolasiński, *Rectifiability of every finite order for stationary integral varifolds*, and of OpenAI, *Almost-everywhere regularity of stationary integral varifolds*; the second formalisation uses the first.

## Interactive atlases

- [Open the geometric measure theory atlas](https://sk197876.github.io/math/atlas/)
- [Open the anisotropic Michael–Simon atlas](https://sk197876.github.io/math/DPGPR2026/atlas/)
- [Open the H-system atlas](https://sk197876.github.io/math/Kolasinski2026hsys/atlas/)
- [Open the higher-order rectifiability atlas](https://sk197876.github.io/math/Kolasinski2026hor/atlas/)
- [Open the almost-everywhere regularity atlas](https://sk197876.github.io/math/OpenAI2026aer/atlas/)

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
| [LovaszPlummer1986](LovaszPlummer1986/README.md) | Lovász and Plummer, *Matching Theory*, Theorem 1.1.3 (the marriage theorem). |
| [Menne2009](Menne2009/README.md) | Ulrich Menne, *Some applications of the isoperimetric inequality for integral varifolds*. |
| [Menne2010](Menne2010/README.md) | Ulrich Menne, *A Sobolev Poincaré type inequality for integral varifolds*. |
| [Zygmund1959](Zygmund1959/README.md) | Antoni Zygmund, *Trigonometric Series*, volume I, the weighted Hardy inequality of chapter I, (9.16). |
| [ONeil1963](ONeil1963/README.md) | Richard O’Neil, *Convolution operators and L(p,q) spaces*. |
| [Simon1983](Simon1983/README.md) | Leon Simon, *Lectures on Geometric Measure Theory*. |
| [Simon1997](Simon1997/README.md) | Leon Simon, *Schauder estimates by scaling*, the absorption lemma of section 4. |
| [Menne2012](Menne2012/README.md) | Ulrich Menne, *Decay estimates for the quadratic tilt-excess of integral varifolds*. |
| [Menne2013](Menne2013/README.md) | Ulrich Menne, *Second order rectifiability of integral varifolds of locally bounded first variation*, Theorem 3.2. |
| [Allard1976](Allard1976/README.md) | Allard and Almgren, *The structure of stationary one dimensional varifolds with positive density*. |
| [Carmo1992](Carmo1992/README.md) | Manfredo P. do Carmo, *Riemannian Geometry*. |
| [Federer1959](Federer1959/README.md) | Herbert Federer, *Curvature measures*. |
| [Grafakos2014](Grafakos2014/README.md) | Loukas Grafakos, *Classical Fourier Analysis*. |
| [Isakov1987](Isakov1987/README.md) | N. M. Isakov, *A global property of approximately differentiable functions*. |
| [Kolasinski2017](Kolasinski2017/README.md) | Sławomir Kolasiński, *Higher order rectifiability of measures via averaged discrete curvatures*. |
| [KolasinskiMenne2017](KolasinskiMenne2017/README.md) | Kolasiński and Menne, *Decay rates for the quadratic and super-quadratic tilt-excess of integral varifolds*. |
| [Santilli2019d](Santilli2019d/README.md) | Mario Santilli, *Rectifiability and approximate differentiability of higher order for sets*. |
| [Whitney1934](Whitney1934/README.md) | Hassler Whitney, *Analytic extensions of differentiable functions defined in closed sets*, Theorem I. |
| [Kolasinski2026hor](Kolasinski2026hor/README.md) | Sławomir Kolasiński, *Rectifiability of every finite order for stationary integral varifolds*, Theorem 1.1. |
| [CalderonZygmund1952](CalderonZygmund1952/blueprint/cz_blueprint.pdf) | Calderón and Zygmund, *On the existence of certain singular integrals*, the results of chapter I used by OpenAI2026aer. |
| [HytonenKairema2012](HytonenKairema2012/blueprint/hk_blueprint.pdf) | Hytönen and Kairema, *Systems of dyadic cubes in a doubling metric space*, the Euclidean adjacent grids. |
| [OpenAI2026aer](OpenAI2026aer/README.md) | OpenAI, *Almost-everywhere regularity of stationary integral varifolds*, Theorem 1.1. |

The statement accounts explain the Rocq declarations used by [the anisotropic Michael–Simon inequality](DPGPR2026/blueprint/dgpr_theorem_1_6_statement.pdf), [the H-system theorem](Kolasinski2026hsys/blueprint/hsys_theorem_4_7_statement.pdf) and [the higher-order rectifiability paper](Kolasinski2026hor/blueprint/hor_statements.pdf). The [blueprint of the almost-everywhere regularity theorem](OpenAI2026aer/blueprint/aer_blueprint.pdf) gives its proof in the form formalised. Open a project's `atlas/index.html` in a browser to explore its dependencies offline.

## Building the libraries

Use GNU Make, Python 3.11 or later and Rocq 9.1 with the [listed MathComp and companion packages](Federer1969/docs/toolchain.txt) available in the active environment. From the repository root, run `make` to compile all thirty-one libraries, or name a project to build it and its prerequisites. For example, `make DPGPR2026` builds the anisotropic Michael–Simon inequality. After building, `make -C Kolasinski2026hsys check` checks the H-system library with the Rocq kernel and `make -C Kolasinski2026hsys audit` prints its theorem assumptions.
