(** Federer (1969), 4.1.32, p. 393: in
    common affine coordinates the literal top-form
    pullback has the determinant of the linear part.
    Reuse the old affine differential, the actual
    smooth pullback and 1.3.4–1.4.1, pp. 16–18.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import FiniteExteriorPowers
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormAffineFibreConstant NormFiniteLinearBound
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps
  ExteriorGrading ExteriorDeterminant AlternatingForms AlternatingDual AlternatingPairing
  CurrentSpaces SmoothTestSpaces SmoothTestEvaluation
  SmoothFormPullbackUP SmoothFormPullbackSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section EuclideanTopFormAffinePullback.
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
Variable z:X.
Local Notation f:=(fun x=>z+L x).
Hypothesis hSmooth:norm_class_all_orders hNX hNX Full f.
Local Notation hImage:=(fun (x:X) (_:True)=>Logic.I).
Local Notation Pull:=(@SmoothFormPullback.operator R h2 n n n Full Full
  hFull hFull f hImage hSmooth).

(** Source for [euclidean_top_form_affine_pullback]:
    the exact coordinate determinant multiplies the
    original top-degree pairing at f(x), by 1.3.4
    and 1.4.1, pp. 16–18, supporting common
    cell multiplicities in 4.1.32, p. 393.
    Translation contributes no differential factor;
    dimension zero retains determinant one. *)
Theorem euclidean_top_form_affine_pullback (phi:DT) x:
  pairing top (ev (Pull (smooth_test_inclusion hE phi)) x)=
    euclidean_det (hom_as_linear L)*
      pairing top (@current_test_value R h2 n Full hFull n phi (f x)).
Proof.
have hBound:=@norm_finite_linear_bounded R X X NX NX hNX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) L.
have hD:=@norm_differential_affine_left R X X NX NX hNX hNX
  Full L z x (hFull x Logic.I) hBound.
rewrite (@smooth_form_pullback_values R n n n Full Full E E ev ev f Pull
  (@SmoothFormPullback.laws R h2 n n n Full Full hFull hFull f hImage hSmooth)
  (smooth_test_inclusion hE phi) x L Logic.I hD).
rewrite A_m_dual_pairing
  (@detE R (euclidean_two_nonzero R) n X (@coordinate_basis R n)
    (@coordinate_basisP R n) (hom_as_linear L) top).
exact:(bilZl (@pairing_bilinear R X R^o n)
  (euclidean_det (hom_as_linear L)) top
  (@current_test_value R h2 n Full hFull n phi (f x))).
Qed.
End EuclideanTopFormAffinePullback.
