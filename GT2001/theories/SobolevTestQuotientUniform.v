(** Gilbarg and Trudinger (2001), Lemma 7.24, p. 169.
    For a compact smooth test the actual difference quotient approaches
    the differentiated test uniformly, including outside its support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric EuclideanCoordinateMetric FiniteCoordinates
  NormDifferentialUP NormDifferentialLocal NormOpenDomainLaws NormClassOneUP NormRegularity
  NormClassOneDirectionalField NormCompactDirectionalQuotient
  SmoothCompactInteriorThickening SmoothCompactSet SmoothTestEvaluation
  Distributions DistributionIteratedDerivative SymmetricMonomialTuples.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest SobolevClassicalDerivative.
From GT2001 Require Import SobolevQuotientIntegration.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UniformQuotient.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ex := (@coordinate_basis R n).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Full := (setT : set X).
Local Notation hFull := (fun x : X => fun _ : Full x => norm_full_domain_interior NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation diff j theta := (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex j)) theta).

Theorem gt_7_24_smooth_test_difference_quotient_uniform (theta : DT) (j : 'I_n) :
  forall epsilon : R, 0 < epsilon -> exists delta : R, 0 < delta /\ forall t,
    0 < `|t| < delta -> forall x,
    `|@gt_7_24_difference_quotient R n (ex j) t (tv theta) x-tv (diff j theta) x| < epsilon.
Proof.
move=> e he.
have [K [P [hKU [hOff hP]]]] := @gt_7_22_smooth_test_whole_extension R n U hU theta.
have hEq x : P x (ex j) = tv (diff j theta) x.
  case: (pselect (U x))=> hx.
  - have hDo := @norm_class_one_differential R X R^o NX NS Full (tv theta) P hP x Logic.I.
    have hDU := @norm_differential_restrict R X R^o NX NS Full U (tv theta)
      x (P x) (fun _ _ => Logic.I) (@hU x hx) hDo.
    symmetry; exact: (@gt_7_22_first_test_derivative R n U hU theta j x (P x) hx hDU).
  have hKx : ~ smooth_compact_carrier K x by move=> hk; exact: hx (@hKU x hk).
  have hP0 := @norm_differential_zero_off_compact R X R^o NX NS GX GS K (tv theta) P hOff
    (fun z => @norm_class_one_differential R X R^o NX NS Full (tv theta) P hP z Logic.I) x hKx.
  have hz : tv (diff j theta) x=0 := smooth_test_value_outside hE (diff j theta) hx.
  by rewrite hP0 hom_zeroE hz.
have [r [hr [C [hKC hTube]]]] := @smooth_compact_interior_thickening R X NX GX n ex
  (@coordinate_basisP R n) Full hFull K.
have hClass := (@norm_class_firstP R X R^o NX NS GX GS Full (tv theta)).2 (ex_intro _ P hP).
have [d [hd hNear]] := @norm_compact_directional_quotient R X R^o NX NS GX GS Full
  (smooth_compact_carrier C) (tv theta) hClass (smooth_compact_is_compact C)
  (fun _ _ => Logic.I) (ex j) e he.
exists (Num.min r d); split; first by rewrite lt_min hr hd.
move=> t /andP [ht htd] x.
move: htd; rewrite lt_min=> /andP [htr htd].
case: (pselect (smooth_compact_carrier C x))=> hx.
- have hStep : 0 < `|t| < d by rewrite ht htd.
  have hPdiff := @norm_class_one_differential R X R^o NX NS Full (tv theta) P hP x Logic.I.
  have h := @hNear x hx t hStep (P x) hPdiff.
  by rewrite -hEq; exact: h.
have hKx : ~ smooth_compact_carrier K x by move=> h; exact: hx (@hKC x h).
have hShift : ~ smooth_compact_carrier K (x+t*:ex j).
  move=> h; apply: hx; apply: (@hTube x (x+t*:ex j) h).
  have eX : x-(x+t*:ex j) = -(t*:ex j) by rewrite opprD addrA subrr add0r.
  rewrite eX inner_normN inner_normZ euclidean_coordinate_unit_norm mulr1.
  exact: ltW htr.
have hP0 := @norm_differential_zero_off_compact R X R^o NX NS GX GS K (tv theta) P hOff
  (fun z => @norm_class_one_differential R X R^o NX NS Full (tv theta) P hP z Logic.I) x hKx.
by rewrite -hEq hP0 hom_zeroE /gt_7_24_difference_quotient !hOff // subrr mulr0 subrr normr0.
Qed.
End UniformQuotient.
