# Allard 1: Introduction (printed pp. 417–420)

[README](../README.md) · [Divergences](divergences.md) · the assumptions audit

Allard introduces varifolds, their weights and their first variation, and
outlines the rectifiability, compactness, isoperimetric and regularity
results of the later chapters. There is no numbered independent theorem
in section 1 to which a Rocq proof should be attached. Its definitions and
announced results are therefore mapped to their exact locations in the
paper rather than restated as newly numbered results.

| Introduction assertion | Formal counterpart | Status |
| --- | --- | --- |
| A varifold is a Radon measure on the Grassmann bundle, and its weight ignores the fibre variable. | 3.1: `is_varifold`, `varifold_weight` | Formalised for M = U = R^n in [`AllardVarifolds.v`](../theories/AllardVarifolds.v). |
| Smooth maps induce maps of varifolds. | 3.2(1): `image_varifold`, `allard_3_2_1` | Formalised in the Euclidean proper-class-one-immersion setting. |
| Homotheties and translations act on varifolds and their weights. | 3.2(2): `allard_3_2_2`, `allard_3_2_2_translation` | Formalised. |
| The first variation δV is the initial rate of change of the weight under deformations. | 4.1–4.2 | Not yet formalised. |
| The rectifiability criterion announced in the introduction. | 5.5(1) | Not yet formalised. |
| Compactness of the announced class of rectifiable varifolds. | 5.6 | Not yet formalised. |
| Compactness of integral varifolds and the isoperimetric inequality. | Sections 6 and 7 | Outside the present sections 1–5 scope. |
| Almgren's nonzero compactly supported stationary integral varifold and its regularity consequences. | Results quoted from Almgren and Morrey, not a theorem re-proved by Allard here | No independent formalisation is claimed. |

The numerical conditions (1), (2) and (3) in the introduction constrain the
first variation by uniform, total-variation and L^q bounds. Their formal
statements belong with the definitions of 4.2 and the estimates of section 5;
they are not independent theorems of section 1. The final regularity
announcements belong to section 8 and are outside the present scope.

Section 1 thus introduces mathematical definitions and later results rather
than a separate proof obligation. The completed named counterparts are
listed in [section 3](section3.md); no assertion beyond them is marked as
proved here.
