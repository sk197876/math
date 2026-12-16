(** Menne (2013), Theorem 3.2, p. 722. Transport the
    tested divergence equation and its gradient norms between
    the unit ball and the ball in the statement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric InnerNormedTopology MeasureUP MeasureRestriction MeasurePushforward
  MeasureScaleIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  InjectivePushforwardIntegral PushforwardMeasurabilityTransfer MeasurableFunctionUP
  MeasurableGraphEquivalence SummableRealFunctionUP.
From Giusti2003 Require Import InteriorAffineBallMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallAffineIntegralTransport.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@giusti_10_35_ball_coordinate R m a r).
Local Notation g := (@giusti_10_35_ball_coordinate_inverse R m a r).
Local Notation B := [set x : T | NX (x-(0:T)) < 1].
Local Notation U := [set x : T | NX (x-a) < r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).
Local Notation c := (r^+m).

Lemma menne_3_2_ball_affine_membership x : B x <-> U (f x).
Proof.
change (NX (x-(0:T)) < 1 <-> U (f x)).
by rewrite subr0 -inner_norm_topologyE; exact: (@giusti_10_35_ball_coordinate_membership R m a r hr).
Qed.

Lemma menne_3_2_ball_affine_unit_pushforward :
  measure_pushforward f (mu B) = measure_scale c^-1 (mu U).
Proof.
have eB : B = [set x : T | `|x| < 1].
  by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE subr0.
by rewrite eB; exact: (@giusti_10_35_restricted_ball_coordinate_pushforward R m a r hr).
Qed.

Lemma menne_3_2_ball_affine_original_pushforward :
  measure_pushforward g (mu U) = measure_scale c (mu B).
Proof.
have h := menne_3_2_ball_affine_unit_pushforward.
have hInv := @giusti_10_35_ball_coordinate_cancel R m a r hr.
have hc : 0 < c := exprn_gt0 _ hr.
apply: funext=> S.
have e : f @^-1` (g @^-1` S) = S.
  by apply/seteqP; split=> x; rewrite /= /preimage hInv.
have hh := congr1 (fun u : set T -> \bar R => u (g @^-1` S)) h.
change (mu B (f @^-1` (g @^-1` S))=(c^-1)%:E*mu U (g @^-1` S))%E in hh.
rewrite e in hh.
change (mu U (g @^-1` S)=c%:E*mu B S)%E.
by rewrite hh muleA -EFinM mulfV ?gt_eqF // mul1e.
Qed.

Local Lemma scaled_real_total_integral (V W : set T) (tau : T -> T) (d : R) :
  injective tau -> 0 < d -> measure_pushforward tau (mu V) = measure_scale d (mu W) ->
  forall (h : T -> R) b, I W h b -> I V (fun x => h (tau x)) (d*b).
Proof.
move=> hInj hd hMu h b hB.
have hi := @measure_scale_integral R T (mu W) (hm W) d hd _ b%:E hB.
rewrite -hMu -EFinM in hi.
have hI := (@injective_pushforward_integral_iff R T T (mu V) (hm V) tau
  (real_total_integrand h) hInj (d*b)%:E).2 hi.
apply: (@measure_integral_graph_equivalent R T (mu V) _ _ _ _ hI)=> x y.
by [].
Qed.

Theorem menne_3_2_ball_affine_integral_to_unit (h : T -> R) b :
  I U h b -> I B (fun x => h (f x)) (c^-1*b).
Proof.
have hc : 0 < c^-1 by rewrite invr_gt0 exprn_gt0.
exact: (@scaled_real_total_integral B U f _ (can_inj (@giusti_10_35_ball_coordinate_cancel R m a r hr))
  hc menne_3_2_ball_affine_unit_pushforward h b).
Qed.

Theorem menne_3_2_ball_affine_integral_to_original (h : T -> R) b :
  I B h b -> I U (fun x => h (g x)) (c*b).
Proof.
exact: (@scaled_real_total_integral U B g c (can_inj (@giusti_10_35_ball_coordinate_inverse_cancel R m a r hr))
  (exprn_gt0 _ hr) menne_3_2_ball_affine_original_pushforward h b).
Qed.

Theorem menne_3_2_ball_affine_measurable_to_original (E : topologicalType) (h : T -> E) :
  is_measure_measurable_function (mu B) (partial_function_total h) ->
  is_measure_measurable_function (mu U) (partial_function_total (fun x => h (g x))).
Proof.
move=> hh.
have hScaled := @measure_scale_measurable_function R T (mu B) (hm B) c E (partial_function_total h) hh.
rewrite -menne_3_2_ball_affine_original_pushforward in hScaled.
have hG := @measurable_function_pushforward_precompose R T T E g (mu U)
  (partial_function_total h) (can_inj (@giusti_10_35_ball_coordinate_inverse_cancel R m a r hr)) hScaled.
by apply: (measurable_function_graph_equivalent _ hG).
Qed.
Theorem menne_3_2_ball_affine_measurable_to_unit (E : topologicalType) (h : T -> E) :
  is_measure_measurable_function (mu U) (partial_function_total h) ->
  is_measure_measurable_function (mu B) (partial_function_total (fun x => h (f x))).
Proof.
have eB : B = [set x : T | `|x| < 1].
  by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE subr0.
by rewrite eB; exact: (@giusti_10_35_ball_coordinate_measurable R m a r hr E h).
Qed.
End BallAffineIntegralTransport.
