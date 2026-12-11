(** Federer (1969), 5.2.2, p. 533, with Federer's erratum.
    The square-integral bound on the derivative passes to the limit
    by 2.4.6 and 2.4.12. A norm bound gamma gives the square bound
    gamma squared in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  NormMetric FiniteNormMetricCompactness PartialFunctionUP PartialFunctionBasic
  PartialFunctionLimitUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureBasic MeasurableFunctionUP MeasureLpNormLowerLimit
  ExtendedLowerLimit ExtendedLowerLimitUP ExtendedRealBoundsUP EllipticL2.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [elliptic_l2_limit_bound]: Federer 5.2.2, p. 533,
    conclusion (|Dg|_U <= gamma). Convergence is needed only
    on the domain of the restricted measure. *)
Theorem elliptic_l2_limit_bound (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R) (B : V -> V -> R)
    (hB : is_inner_product B) (U : set X)
    (f : nat -> X -> inner_metric_space hB) (g : X -> inner_metric_space hB)
    (gamma : R) :
  is_measure mu ->
  (forall i, is_measure_measurable_function (measure_restrict mu U)
    (partial_function_total (f i))) ->
  is_measure_measurable_function (measure_restrict mu U)
    (partial_function_total g) ->
  (forall x, U x -> (fun i => f i x) @ \oo --> g x) ->
  (forall i, elliptic_l2_norm (measure_restrict mu U)
    (partial_function_total (f i)) <= gamma%:E) ->
  elliptic_l2_norm (measure_restrict mu U) (partial_function_total g) <= gamma%:E.
Proof.
move=> hm hf hg hCvg hBound.
pose nu := measure_restrict mu U.
have hnu := measure_restrict_is_measure hm U.
pose W := real_norm_metric_space (inner_norm_real_norm hB).
pose j (v : inner_metric_space hB) := (v : W).
have hj : continuous j.
  apply: (@inner_to_given_norm_continuous R V B hB _ (inner_norm_real_norm hB) 1%R).
  - exact: ler01.
  - by move=> v; rewrite mul1r.
have hAlmost : measure_almost_everywhere nu
    (partial_function_limit_locus (fun i => partial_function_total (fun x => j (f i x)))
      (partial_function_total (fun x => j (g x)))).
  have hU : measure_almost_everywhere nu U.
    rewrite /measure_almost_everywhere /nu /measure_restrict setICr.
    exact: measure_empty hm.
  apply: (@measure_almost_everywhere_mono R X nu hnu _ _ _ hU)=> x hx.
  exists (fun i => j (f i x)), (j (g x)); split; first by [].
  split; first by [].
  move=> O hO.
  exact: (hCvg x hx _ (hj (g x) O hO)).
have hP : (1 <= 2 :> R)%R by rewrite ler1n.
have hFatou := @measure_lp_norm_lower_semicontinuous R X V (inner_norm hB)
  (inner_norm_real_norm hB) nu hnu 2%R
  (fun i => partial_function_total (fun x => j (f i x)))
  (partial_function_total (fun x => j (g x))) hP
  (fun i => elliptic_inner_norm_measurable hnu (hf i))
  (elliptic_inner_norm_measurable hnu hg) hAlmost.
apply: (le_trans hFatou).
apply: (extended_real_supremum_least (extended_lower_limit_laws _)).
move=> a [i hi]; exact: (le_trans (hi i (leqnn _)) (hBound i)).
Qed.
