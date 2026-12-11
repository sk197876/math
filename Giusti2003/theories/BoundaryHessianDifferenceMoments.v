(** Giusti (2003), section 10.2, equations (10.38)–(10.39).
    Use the triangle inequality and the quadratic bound for two
    summands on each column of the weak Hessian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric InnerNormInequalities Hom MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  EllipticFiniteTestIntegrals EllipticGradientTestBound PartialFunctionBasic MeasurableFunctionUP
  HilbertFormCompactness RealNormUP HomCompositionDeterminant FiniteNormMetricPolish.
From Giusti2003 Require Import BoundaryTraceDifferenceMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianDifferenceMoments.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M f := (@is_measure_measurable_function R E HT mu (partial_function_total (f : E -> HT))).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation sqM F a := (M F /\ I (sq F) a).
Local Notation full F x := (\sum_(i < m) sq (F i) x).

Lemma giusti_10_38_column_square_sum_bound (U V Z : E -> H) a b d :
  (forall x, U x=V x+Z x) ->
  I (sq U) a -> I (sq V) b -> I (sq Z) d -> a <= 2*(b+d).
Proof.
move=> hE hu hv hz.
have hI := @real_total_integral_add R E mu hm _ _ _ _ hv hz.
have hB := @real_total_integral_scale R E mu hm _ _ 2 hI.
apply: (@elliptic_total_integral_le R E mu hm _ _ _ _ hu hB)=> x.
have hV := inner_norm_nonnegative hH (V x).
have hZ := inner_norm_nonnegative hH (Z x).
have hU := inner_norm_nonnegative hH (U x).
have h1 : sq U x <= (NH (V x)+NH (Z x))^+2.
  rewrite (ler_sqr hU (addr_ge0 hV hZ)) hE.
  exact: inner_norm_triangle.
apply: le_trans h1 _.
rewrite -subr_ge0.
have e0 : 2*(sq V x+sq Z x)-(NH (V x)+NH (Z x))^+2 = (NH (V x)-NH (Z x))^+2 by ring.
by rewrite e0 sqr_ge0.
Qed.

Theorem giusti_10_38_hessian_difference_moments (W Z : 'I_m -> E -> H) a b :
  (forall i, exists ai, sqM (W i) ai) -> (forall i, exists bi, sqM (Z i) bi) ->
  I (fun x => full W x) a -> I (fun x => full Z x) b ->
  exists d : 'I_m -> R, (forall i, sqM (fun x => W i x-Z i x) (d i)) /\
    (\sum_i d i) <= 2*(a+b).
Proof.
move=> hW hZ hA hB.
have [p hp] := choice hW.
have [q hq] := choice hZ.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hEach i := @giusti_10_25_field_difference_moment R E H _ hH mu hm hSep
  (W i) (Z i) (p i) (q i) (hp i) (hq i).
have [d hd] := choice hEach.
exists d; split; first by move=> i; exact: (hd i).1.
have hP := @elliptic_finite_test_integrals_sum R E mu hm 'I_m (fun i => sq (W i)) p (fun i => (hp i).2).
have hQ := @elliptic_finite_test_integrals_sum R E mu hm 'I_m (fun i => sq (Z i)) q (fun i => (hq i).2).
have ep := EFin_inj (measure_integral_unique hA hP).
have eq := EFin_inj (measure_integral_unique hB hQ).
rewrite ep eq -big_split mulr_sumr.
by apply: ler_sum=> i _; exact: le_trans (ler_norm _) (hd i).2.
Qed.

Theorem giusti_10_38_hessian_sum_moments (W V Z : 'I_m -> E -> H) a b d :
  (forall i x, W i x=V i x+Z i x) ->
  I (fun x => full W x) a -> I (fun x => full V x) b -> I (fun x => full Z x) d ->
  a <= 2*(b+d).
Proof.
move=> hE hu hv hz.
have hI := @real_total_integral_add R E mu hm _ _ _ _ hv hz.
have hB := @real_total_integral_scale R E mu hm _ _ 2 hI.
apply: (@elliptic_total_integral_le R E mu hm _ _ _ _ hu hB)=> x.
rewrite -big_split mulr_sumr.
apply: ler_sum=> i _.
have e0 : 2*(sq (V i) x+sq (Z i) x)-sq (W i) x =
    (NH (V i x)-NH (Z i x))^+2+
    ((NH (V i x)+NH (Z i x))^+2-(NH (W i x))^+2) by ring.
rewrite -subr_ge0 e0.
apply: addr_ge0 (sqr_ge0 _) _.
rewrite subr_ge0 (ler_sqr (inner_norm_nonnegative hH _) (addr_ge0 (inner_norm_nonnegative hH _) (inner_norm_nonnegative hH _))).
by rewrite hE; exact: inner_norm_triangle.
Qed.
End BoundaryHessianDifferenceMoments.
