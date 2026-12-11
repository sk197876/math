(** Federer (1969), 4.5.9 (6), p. 489. Remove the vertical cutoffs
    on the base side by dominated convergence in the actual integrals
    of the constant density and of the given top density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureSplit
  MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialZeroExtension ExtendedRealOrderLimit SummableRealFunctionUP
  AlternatingPairing
  SummableRealArithmetic CurrentSliceFlatLength
  OpenEuclideanCharacteristicCurrent NormalTopCoefficient NormalTopSlabForm
  NormalTopCutoff NormalTopCylinderLimit SubgraphCurrentStatement
  SubgraphCurrentBoundary SubgraphCurrentDetermined SubgraphCutoffTopTest
  SubgraphBetaTestLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBetaBaseLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation DB := (@current_test_space R h2 n setT hV n).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation cvX := (@current_value R h2 (n + 1) setT hU n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation beta := (@normal_top_cutoff R).

(** Source for [subgraph_base_euclidean_current]: the original E^n
    in the second identity of Federer 4.5.9 (6), p. 482. This is
    the characteristic top current of the whole base space. *)
Definition subgraph_base_euclidean_current : C :=
  @open_euclidean_characteristic_current R h2 n setT hV setT
    (measure_measurable_whole hm).

(** Source for [subgraph_base_euclidean_action]: the ordinary top
    action E^n of Federer 4.5.9 (6), p. 482, integrates the coordinate
    coefficient against Lebesgue measure. *)
Lemma subgraph_base_euclidean_action (phi : DB) :
  is_measure_integral Leb (real_total_integrand (coef phi))
    (cv subgraph_base_euclidean_current phi)%:E.
Proof.
have h := @open_euclidean_characteristic_current_action R h2 n setT hV
  setT (measure_measurable_whole hm) phi.
have e : (fun x : Z => pairing (@normal_top_unit_vector R n)
    (@current_test_value R h2 n setT hV n phi x)) = coef phi.
  apply: funext => x; symmetry; exact: subgraph_current_coefficient_pairing.
rewrite /is_measure_subset_integral e in h.
apply: (measure_integral_graph_equivalent _ h) => x z.
exact: partial_function_zero_extension_on Logic.I.
Qed.

(** Source for [subgraph_beta_weight_limit]: the beta_j(f(x))
    factor tends to one and has absolute value at most one, as used
    in the last limit in Federer 4.5.9 (6), p. 489. *)
Local Lemma subgraph_beta_weight_limit (f q : Z -> R) (a : nat -> R) b :
  (forall j, is_measure_integral Leb
    (real_total_integrand (fun x => beta j.+1 (f x) * q x)) (a j)%:E) ->
  is_measure_integral Leb (real_total_integrand q) b%:E ->
  extended_order_limit (fun j => (a j)%:E) b%:E.
Proof.
move=> ha hb.
have hAbs := summable_real_absolute hm (ex_intro _ b hb).
apply: (@real_pointwise_dominated_known_integral_limit R Z Leb hm
  (fun j x => beta j.+1 (f x) * q x) q (fun x => `|q x|) a b hAbs ha hb).
- move=> j x; have /andP[h0 h1] := normal_top_cutoff_range j.+1 (f x).
  have h := ler_wpM2r (normr_ge0 (q x)) h1.
  by rewrite mul1r in h; rewrite normrM (ger0_norm h0).
- move=> x; apply: normal_top_eventual_limit.
  have [N hN] := normal_top_cutoff_eventually (f x).
  exists N => j hj; by rewrite (hN j.+1 (leqW hj)) mul1r.
Qed.

(** Source for [subgraph_beta_base_limits]: the two finite cutoff
    actions converge to E^n(phi) and T(phi) on the base side of
    Federer 4.5.9 (6), p. 489. *)
Theorem subgraph_beta_base_limits (f : Z -> R) (T : C) (phi : DB) :
  @subgraph_current_hypotheses R h2 n T f ->
  extended_order_limit (fun j => (cvX (S f)
    (@subgraph_beta_top_test R h2 n phi j))%:E)
    (cv subgraph_base_euclidean_current phi)%:E /\
  extended_order_limit (fun j => (cvX (S f)
    (@subgraph_beta_height_top_test R h2 n phi j))%:E) (cv T phi)%:E.
Proof.
move=> hHyp; have [_ hRes _] := hHyp.
have hTests j := @subgraph_beta_top_test_actions R h2 n f T phi j hHyp.
split.
  apply: (@subgraph_beta_weight_limit f (coef phi) _ _).
    by move=> j; exact: (hTests j).1.
  exact: subgraph_base_euclidean_action.
apply: (@subgraph_beta_weight_limit f (fun x => f x * coef phi x) _ _).
  move=> j; have hI := (hTests j).2.
  have e : (fun x : Z => (beta j.+1 (f x) * f x) * coef phi x) =
      (fun x => beta j.+1 (f x) * (f x * coef phi x)).
    by apply: funext => x; rewrite mulrA.
  by rewrite e in hI.
rewrite (funext (fun x => mulrC (f x) (coef phi x))).
exact: hRes.
Qed.

End SubgraphBetaBaseLimit.
