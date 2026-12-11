(** Federer (1969), 4.1.32, p. 393: changes of
    orientation of the original affine convex cells.
    The top-degree pullback coefficient is exactly the
    determinant from 1.3.4, p. 16. This supporting law
    uses the actual smooth pullback and the differential
    of the original linear map, rather than a new form
    or current construction.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import FiniteExteriorPowers
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormFiniteLinearBound NormRegularity NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorDeterminant
  AlternatingForms AlternatingDual AlternatingPairing CurrentSpaces
  SmoothTestSpaces SmoothTestEvaluation SmoothFormPullbackUP SmoothFormPullbackSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section EuclideanTopFormLinearPullback.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation E:=(@current_smooth_space R h2 n Full hFull n).
Local Notation ev:=(@current_smooth_value R h2 n Full hFull n).
Local Notation hE:=(@current_smooth_space_laws R h2 n Full hFull n).
Local Notation DT:=(@current_test_space R h2 n Full hFull n).
Local Notation top:=(e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable L:Hom X X.
Hypothesis hSmooth:norm_class_all_orders hNX hNX Full L.
Local Notation hImage:=(fun (x:X) (_:True)=>Logic.I).
Local Notation Pull:=(@SmoothFormPullback.operator R h2 n n n Full Full
  hFull hFull L hImage hSmooth).

(** Source for [euclidean_top_form_linear_pullback]:
    the coordinate-oriented top-form pullback has the
    original determinant coefficient, by 1.3.4 and
    1.4.1, pp. 16–18, supporting the sign change of
    the literal cells in 4.1.32, p. 393. The
    original test is evaluated only through its actual
    smooth inclusion; dimension zero remains included. *)
Theorem euclidean_top_form_linear_pullback (phi:DT) x:
  pairing top (ev (Pull (smooth_test_inclusion hE phi)) x)=
    euclidean_det (hom_as_linear L)*
      pairing top (@current_test_value R h2 n Full hFull n phi (L x)).
Proof.
have hBound:=@norm_finite_linear_bounded R X X NX NX hNX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) L.
have hD:=@norm_differential_linear R X X NX NX hNX hNX
  Full x L (hFull x Logic.I) hBound.
rewrite (@smooth_form_pullback_values R n n n Full Full E E ev ev L Pull
  (@SmoothFormPullback.laws R h2 n n n Full Full hFull hFull L hImage hSmooth)
  (smooth_test_inclusion hE phi) x L Logic.I hD).
rewrite A_m_dual_pairing
  (@detE R (euclidean_two_nonzero R) n X (@coordinate_basis R n)
    (@coordinate_basisP R n) (hom_as_linear L) top).
exact:(bilZl (@pairing_bilinear R X R^o n)
  (euclidean_det (hom_as_linear L)) top
  (@current_test_value R h2 n Full hFull n phi (L x))).
Qed.
End EuclideanTopFormLinearPullback.
