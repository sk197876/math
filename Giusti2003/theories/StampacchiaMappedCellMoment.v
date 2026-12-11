(** Giusti (2003), section 10.4, application of Theorem 2.14.
    A quadratic comparison on a set containing the image of a
    partition cell bounds the pulled-back comparison on that cell.
    This is the restriction of the Lebesgue moment bound to the
    two physical domains. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions LipschitzUP CoveringFamilyUP MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP
  RestrictedTotalLone TotalScalarCutoff.
From Giusti2003 Require Import StampacchiaLipschitzMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaMappedCellMoment.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variables (F G : E -> E) (L K : R).
Hypotheses (hFG : cancel F G) (hGF : cancel G F)
  (hF : is_metric_lipschitz_bound setT F L) (hG : is_metric_lipschitz_bound setT G K)
  (hK : 0 < K).

Theorem giusti_10_63_bilipschitz_cell_moment (C D : set E) (q : E -> R) s :
  measure_measurable Leb D -> (forall x, C x -> D (F x)) ->
  (forall x, 0 <= q x) ->
  is_measure_integral (measure_restrict Leb D) (real_total_integrand q) s%:E ->
  exists t, is_measure_integral (measure_restrict Leb C)
    (real_total_integrand (fun x => q (F x))) t%:E /\ 0 <= t <= K^+m*s.
Proof.
move=> hD hCD hPos hI.
pose c := total_scalar_cutoff D q.
have hC0 x : 0 <= c x.
  case: (pselect (D x))=> hx; first by rewrite /c total_scalar_cutoff_on //; exact: hPos.
  by rewrite /c total_scalar_cutoff_off.
have hC := (@restricted_real_integral_cutoff_iff R E Leb hm D q s%:E hD).1 hI.
have [t [ht hT]] := @giusti_10_63_bilipschitz_pullback_moment R m F G L K hFG hGF hF hG C c s hK hC0 hC.
exists t; split; last exact hT.
apply: (@measure_integral_almost_equal R E (measure_restrict Leb C) (measure_restrict_is_measure hm C) _ _ _ ht).
apply: (@measure_almost_everywhere_mono R E (measure_restrict Leb C) (measure_restrict_is_measure hm C) _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hm C))=> x hx.
exists (q (F x))%:E.
by rewrite !real_total_integrand_graph /c (total_scalar_cutoff_on _ (hCD x hx)).
Qed.
End StampacchiaMappedCellMoment.
