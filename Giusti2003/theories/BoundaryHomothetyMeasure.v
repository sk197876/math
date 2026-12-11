(** Giusti (2003), section 10.2, p. 357. Push the restricted
    Lebesgue measure forward under the homothety used for
    Theorem 10.7.  The upper half-space is invariant and the
    open half-cube is taken to the half-cube of the new radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates EuclideanLebesgueDimensions EuclideanDilationPushforward MeasureUP
  MeasureRestriction MeasurePushforward MeasureScaleIntegral MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP RadonWeightedPushforwardIntegral PushforwardMeasurabilityTransfer
  PartialFunctionUP PartialFunctionBasic MeasurableGraphEquivalence ExtendedRealOrderTopology.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeDilation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomothetyMeasure.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Q := (@giusti_10_7_half_cube R n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Lemma giusti_10_7_inverse_radius_positive : 0 < r^-1.
Proof. by rewrite invr_gt0. Qed.
Local Notation hRi := giusti_10_7_inverse_radius_positive.
Local Notation T := (fun x : E => (r^-1*:x : E)).
Local Notation S := (fun x : E => (r*:x : E)).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).

Lemma giusti_10_7_inverse_dilation_half_space : T @^-1` half = half.
Proof.
apply/seteqP; split=> x hx.
- change (is_true (0 < (r^-1*:x) ord0)) in hx.
  change (is_true (0 < x ord0)).
  rewrite -(ltr_pM2l hRi) mulr0.
  by rewrite ffunE in hx.
change (is_true (0 < (r^-1*:x) ord0)).
by rewrite ffunE mulr_gt0 ?invr_gt0.
Qed.

Lemma giusti_10_7_dilation_restrict (W : set E) :
  measure_pushforward T (mu (T @^-1` W))=measure_scale (r^+m) (mu W).
Proof.
apply: funext=> B.
have e : (T @^-1` W) `&` (T @^-1` B)=T @^-1` (W `&` B) by [].
rewrite /measure_pushforward /measure_restrict e.
exact: (congr1 (fun nu => nu (W `&` B)) (@euclidean_inverse_dilation_pushforward R m r hr)).
Qed.

Lemma giusti_10_7_dilation_measurable (W : set E) (Y : topologicalType) (f : E -> Y) :
  is_measure_measurable_function (mu W) (partial_function_total f) ->
  is_measure_measurable_function (mu (T @^-1` W)) (partial_function_total (fun x => f (T x))).
Proof.
move=> hf.
have hT : cancel T S by move=> x; rewrite scalerA mulfV ?gt_eqF // scale1r.
have hP : is_measure_measurable_function (measure_pushforward T (mu (T @^-1` W))) (partial_function_total f).
  rewrite giusti_10_7_dilation_restrict.
  exact: (@measure_scale_measurable_function R E (mu W) (hM W) (r^+m) _ _ hf).
have h := @measurable_function_pushforward_precompose R E E Y T (mu (T @^-1` W)) _
  (can_inj hT) hP.
apply: (@measurable_function_graph_equivalent R E Y _ _ _ _ h)=> x z.
exact: iff_refl.
Qed.

Theorem giusti_10_7_dilation_integral (W : set E) (f : E -> R) b :
  I W f b -> I (T @^-1` W) (fun x => f (T x)) ((r^+m)*b).
Proof.
move=> hf.
have hT : cancel T S by move=> x; rewrite scalerA mulfV ?gt_eqF // scale1r.
have hR : 0 < r^+m by rewrite exprn_gt0.
have hP : is_measure_integral (measure_pushforward T (mu (T @^-1` W))) (real_total_integrand f) ((r^+m)*b)%:E.
  rewrite giusti_10_7_dilation_restrict.
  by move: (@measure_scale_integral R E (mu W) (hM W) (r^+m) hR _ b%:E hf); rewrite -EFinM.
have hM0 := @measurable_function_pushforward_precompose R E E (extended_real_line R)
  T (mu (T @^-1` W)) (real_total_integrand f) (can_inj hT) hP.1.
have hComp : is_measure_measurable_function (mu (T @^-1` W)) (real_total_integrand (fun x => f (T x))).
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) _ _ _ _ hM0)=> x z.
  change ((partial_function_graph (real_total_integrand f) (T x) z) <->
    partial_function_graph (real_total_integrand (fun y => f (T y))) x z).
  by rewrite !real_total_integrand_graph.
exact: (@real_total_pushforward_integral_iff R E E (mu (T @^-1` W)) (hM (T @^-1` W)) T f hComp _).2 hP.
Qed.
End BoundaryHomothetyMeasure.
