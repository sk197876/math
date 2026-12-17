(** Federer (1969), 4.5.15, p. 510. Pass the sharp bound from
    regularisations to their L1 limit. Extract an almost everywhere
    converging subsequence by 2.3.8–10, pp. 78–80, and apply Fatou
    to the positive power, as in 2.4.6 and 2.4.12, pp. 83 and 87. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric RealPower RealPowerContinuity RealPowerSuccessor
  ExtendedRealOrderTopology ExtendedRealOrderLimit ExtendedConvergentLowerLimit ExtendedLowerLimitUP ExtendedLowerLimit
  ExtendedPositivePower TotalExtendedLowerLimit TotalLowerLimitPowerBound RealErrorOrderLimit
  ScalarNormMetricCompleteness BoundedRealFunctionLowerLimit SummableRealFunctionUP MeasurableNormedFunctionUP
  PartialFunctionUP PartialFunctionBasic TotalScalarLpUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality
  MeasureConvergentSubsequence MeasureScalarL1Convergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_sobolev_lone_passage]: regularization
    in the subcritical inequality of Federer 4.5.15, p. 510. *)
Theorem subgraph_sobolev_lone_passage (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (u : nat -> X -> R) (f : X -> R)
    (a I : nat -> R) (q B : R) :
  0 < q -> 0 <= B ->
  (forall j, is_measurable_normed_function mu (total_scalar_function (u j))) ->
  is_measurable_normed_function mu (total_scalar_function f) ->
  (forall j, is_measure_integral mu (real_total_integrand (fun x => `|u j x-f x|)) (a j)%:E) ->
  (forall e : R, 0 < e -> exists k, forall j, (k<=j)%N -> 0 <= a j < e) ->
  (forall j, 0 <= I j /\
    is_measure_integral mu (real_total_integrand (fun x => real_power `|u j x| q)) (I j)%:E /\
    real_power (I j) q^-1 <= B) ->
  exists F : R, 0 <= F /\
    is_measure_integral mu (real_total_integrand (fun x => real_power `|f x| q)) F%:E /\
    real_power F q^-1 <= B.
Proof.
move=> hq hB hUM hFM hA hA0 hI.
have hAlim : extended_order_limit (fun j => (a j)%:E) 0%E.
  apply: (@real_error_extended_order_limit R a 0)=> e he.
  have [k hk] := hA0 e he.
  exists k=> j hj; have /andP [h0 h1] := hk j hj.
  by rewrite subr0 (ger0_norm h0).
have hConv := @real_total_l1_converges_in_measure R X mu hm u f a hA hAlim.
have [s [hs hS]] := @convergent_in_measure_almost_subsequence R X R^o
  (fun t : R => `|t|) (@scalar_absolute_value_norm R) (@scalar_norm_metric_complete R)
  mu hm (fun j => total_scalar_function (u j)) (total_scalar_function f) hUM hFM hConv.
pose v (j : nat) x := (`|u (s j) x|)%:E.
have hV0 j x : (0 <= v j x)%E by rewrite lee_fin normr_ge0.
have hVI j : is_measure_integral mu
    (partial_function_total (fun x => (extended_positive_power (v j x) q : extended_real_line R))) (I (s j))%:E.
  apply: (measure_integral_graph_equivalent _ (hI (s j)).2.1)=> x z.
  exact: real_total_integrand_graph.
have hIB j : I (s j) <= real_power B q.
  have [h0 [_ h1]] := hI (s j).
  have h := real_power_monotone (real_power_nonnegative _ _) h1 hq.
  by rewrite real_power_inverse_power in h.
have [F [/andP [hF0 hF1] hFI]] :=
  @total_lower_limit_power_integral_bound R X mu hm v q (fun j => I (s j))
    (real_power B q) hV0 hq hVI hIB.
exists F; split=> //; split; last first.
  have hqi : 0 < q^-1 by rewrite invr_gt0.
  have h := real_power_monotone hF0 hF1 hqi.
  by rewrite real_power_root_cancel in h.
apply: (measure_integral_almost_equal hm hFI).
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hS)=> x hx.
have hLimit := @total_scalar_limit_locus_order_limit R X (fun j => u (s j)) f x hx.
have hAbs : extended_order_limit (fun j => v j x) (`|f x|)%:E.
  apply: (@real_error_extended_order_limit R (fun j => `|u (s j) x|) `|f x|)=> e he.
  have [k hk] := @extended_finite_order_limit_error R (fun j => u (s j) x) (f x) e hLimit he.
  exists k=> j hj; exact: le_lt_trans (ler_dist_dist _ _) (hk j hj).
have e := @extended_lower_limit_unique R (fun j => v j x) _ _
  (extended_lower_limit_laws _) (extended_convergent_lower_limit hAbs).
exists (real_power `|f x| q)%:E; split.
  change (extended_positive_power (total_extended_lower_limit v x) q = (real_power `|f x| q)%:E).
  by rewrite /total_extended_lower_limit e.
exact/real_total_integrand_graph.
Qed.
