(** Menne (2013), Lemma 3.6, pp. 725–726. The pointwise
    segment estimate for the value difference quotient.
    A norming functional reduces the vector estimate to the
    scalar fundamental theorem used in Gilbarg–Trudinger (7.41). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric RealNormUP HilbertFormCompactness
  InnerConvex NormDifferentialUP NormClassOneUP NormClassOneLinearPostcompose
  DifferenceQuotientBasics ContinuousRealFunctional
  LebesgueScalarMeasure LebesgueCharacteristicQuotients RealMetricBackground
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  RestrictedIntegralIdentity EllipticGradientTestBound
  SummableRealFunctionUP SummableRealArithmetic.
From GT2001 Require Import PotentialMeanRay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothDifferenceQuotientSegment.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation J := [set t : RT | t \in `[0,1]].
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation mu := (measure_restrict Leb J).
Local Notation hm := (measure_restrict_is_measure hLeb J).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem menne_3_6_segment_gradient_length_bound (U : set T) (u : X -> Y) (F : X -> H)
    (x z : X) a :
  is_inner_convex U -> is_norm_class_one_field NX NY U u F ->
  U x -> U (x+z) -> I (fun t => NH (F (x+t*:z))) a ->
  NY (u (x+z)-u x) <= NX z*a.
Proof.
move=> hU hu hx hxz ha.
have [l [_ [hL hEq]]] := @continuous_norming_real_functional R Y NY (inner_norm_real_norm hY)
  (u (x+z)-u x).
pose L := @hom_of_linear R Y R^o l.
have hLB : norm_bounded_linear NY NS L.
  exists 1; split; first exact ler01.
  by move=> y; rewrite hom_of_linearE mul1r.
have hComp := @norm_class_one_linear_postcompose R X Y R^o NX NY NS
  (inner_norm_real_norm hX) (@scalar_absolute_value_norm R) U u F L hu hLB.
have hX1 : U (x+(1:R)*:z) by rewrite scale1r.
have hLine := @gt_7_16_segment_integral R m U (fun x => L (u x)) (fun x => hom_comp L (F x))
  x z 1 hU hComp ler01 hx hX1.
have hJ := @lebesgue_closed_test_interval_measurable R 0 1.
have hI := (@restricted_integral_zero_extension_iff R RT Leb hLeb J _ _ hJ).2 hLine.
have e : L (u (x+1*:z))-L (u x)=NY (u (x+z)-u x).
  by rewrite scale1r !hom_of_linearE -linearB hEq.
rewrite e in hI.
have hScale := @real_total_integral_scale R RT mu hm _ _ (NX z) ha.
apply: (@elliptic_total_integral_le R RT mu hm _ _ _ _ hI hScale)=> t.
rewrite hom_compE hom_of_linearE mulrC.
exact: le_trans (ler_norm _) (le_trans (hL _) (@hilbert_hom_apply_bound R m k (F (x+t*:z)) z)).
Qed.
End SmoothDifferenceQuotientSegment.
