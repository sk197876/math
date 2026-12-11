(** Giusti (2003), Lemma 8.1, pp. 264–265, and Theorem 10.3, p. 352.
    For a smooth compact test on the upper half-space, the tangential
    bound is uniform as the step tends to zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  FiniteCoordinates NormMetric HilbertFormCompactness Hom NormClassOneUP
  DifferenceQuotientBasics MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP RestrictedTotalLone TotalScalarCutoff
  EllipticSystemForms EllipticTestGradient CurrentMapDifferential.
From Giusti2003 Require Import VectorDifferenceQuotientSquare TangentialDifferenceSmoothTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HalfSpaceUniformBound.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb U).
Local Notation It nu f a := (is_measure_integral nu (real_total_integrand f) a%:E).

Hypothesis hU : measure_measurable Leb U.

Local Lemma giusti_half_space_integral (f : E -> R) a :
  (forall x, ~ U x -> f x = 0) -> (It mu f a <-> It Leb f a).
Proof.
move=> hOff.
have h := @restricted_real_integral_cutoff_iff R E Leb hLeb U f a%:E hU.
have eF : total_scalar_cutoff U f = f.
  apply: funext=> x; case: (pselect (U x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hOff.
by rewrite eF in h.
Qed.

Theorem giusti_8_1_tangential_smooth_square (u : X -> Y) (D : X -> Hom X Y)
    (e : X) (t a : R) :
  is_elliptic_system_test U u -> is_norm_class_one_field NX NY setT u D ->
  normal e = 0 -> t != 0 -> It mu (fun x => (NY (D x e))^+2) a ->
  exists b : R, It mu (fun x => (NY (difference_quotient_dir u e t x))^+2) b /\
    `|b| <= a.
Proof.
move=> hTest hD hE ht hA.
have [_ [K [hK [hKU hOff]]]] := hTest.
have hKT := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R n.+1)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
have hD0 x : ~ K x -> D x = 0.
  move=> hx.
  have eD := @current_map_differential_unique R n.+1 k setT u x (D x)
    (norm_class_one_differential hD (I : setT x)).
  rewrite -eD.
  exact: (@elliptic_test_gradient_support R n.+1 k u K hK hOff x hx).
have hDOff x : ~ U x -> (NY (D x e))^+2 = 0.
  move=> hx; have h : ~ K x by move=> hxk; exact: hx (hKU x hxk).
  by rewrite hD0 // hom_zeroE inner_norm0 expr0n.
have hAFull := (@giusti_half_space_integral (fun x => (NY (D x e))^+2) a hDOff).1 hA.
have [b [hb hBound]] := @giusti_8_1_vector_difference_square R n.+1 k
  u D hD K e t a ht hKT ltac:(by move=> x hx; rewrite hD0 ?hom_zeroE) hAFull.
exists b; split=> //.
have [_ [L [_ [hLU hL]]]] := @giusti_8_4_tangential_smooth_difference R n k e hE u t hTest.
have hQOff x : ~ U x -> (NY (difference_quotient_dir u e t x))^+2 = 0.
  move=> hx; have h : ~ L x by move=> hxl; exact: hx (hLU x hxl).
  by rewrite hL // inner_norm0 expr0n.
exact ((@giusti_half_space_integral (fun x => (NY (difference_quotient_dir u e t x))^+2)
  b hQOff).2 hb).
Qed.
End HalfSpaceUniformBound.
