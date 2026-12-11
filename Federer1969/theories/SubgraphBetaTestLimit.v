(** Federer (1969), 4.5.9 (6), pp. 488–489. At each fixed positive
    cutoff index, the two weighted graph test actions pass to the
    subgraph boundary of a measurable locally normal top density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground NormMetricScaleContinuity
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces EuclideanLebesgueDimensions MeasureIntegralUP
  SummableRealFunctionUP NormalTopSlabForm NormalTopCoefficient
  NormalTopCutoff SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphCutoffTopTest SubgraphCutoffScalarLipschitz SubgraphCutoffScalarLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBetaTestLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation DB := (@current_test_space R h2 n setT hV n).
Local Notation cv := (@current_value R h2 (n + 1) setT hU n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation beta := (@normal_top_cutoff R).

(** Source for [subgraph_height_cutoff_continuous]: the scalar weights
    in Federer 4.5.9 (6), pp. 488–489, are continuous, as follows
    from their Lipschitz bounds. *)
Local Lemma subgraph_height_cutoff_continuous (k : R -> R) L :
  0 <= L -> (forall a b, `|k a-k b| <= L*`|a-b|) ->
  continuous (k : real_line_metric R -> real_line_metric R).
Proof.
move=> hL hK.
apply: (@metric_fixed_lipschitz_continuous R (real_line_metric R)
  (real_line_metric R) k L hL) => a b.
exact: hK.
Qed.

(** Source for [subgraph_beta_top_test_actions]: the finite-height
    identities in the proof of Federer 4.5.9 (6), p. 489. For each
    positive beta index these are actual compact ambient tests. *)
Theorem subgraph_beta_top_test_actions (f : Z -> R) (T : C) (phi : DB) j :
  @subgraph_current_hypotheses R h2 n T f ->
  is_measure_integral Leb
    (real_total_integrand (fun x => beta j.+1 (f x) * coef phi x))
    (cv (S f) (@subgraph_beta_top_test R h2 n phi j))%:E /\
  is_measure_integral Leb
    (real_total_integrand (fun x => (beta j.+1 (f x) * f x) * coef phi x))
    (cv (S f) (@subgraph_beta_height_top_test R h2 n phi j))%:E.
Proof.
move=> hHyp.
have [L [hL hLK]] := @subgraph_cutoff_scalar_lipschitz R.
have [M [hM hMK]] := @subgraph_cutoff_scalar_height_lipschitz R.
have hL0 : 0 <= L / j.+1%:R by rewrite divr_ge0 ?ltW ?ler0n.
have hj : (0 < j.+1)%N by rewrite ltn0Sn.
have hK0 a b := hLK j.+1 a b hj.
have hK1 a b := hMK j.+1 a b hj.
have hBeta t : `|beta j.+1 t| <= 1.
  have /andP[h0 h1] := normal_top_cutoff_range j.+1 t.
  by rewrite ger0_norm.
have hC := subgraph_height_cutoff_continuous hL0 hK0.
have hC' := subgraph_height_cutoff_continuous (ltW hM) hK1.
split.
  apply: (@subgraph_cutoff_scalar_limit R h2 n f T phi
    (@subgraph_beta_top_test R h2 n phi j) (beta j.+1) 1 (L/j.+1%:R)
    hHyp hC ler01 hBeta hL0 hK0).
  move=> v hv.
  exact: (@subgraph_beta_top_test_graph_actions R h2 n phi j v hv).1.
have hB : 0 <= (2 * j.+1%:R : R) by rewrite mulr_ge0 ?ler0n.
have hBetaH t : `|beta j.+1 t * t| <= 2 * j.+1%:R.
  have [ht|ht] := leP `|t| (2 * j.+1%:R).
    have h := ler_wpM2r (normr_ge0 t) (hBeta t).
    rewrite mul1r in h.
    rewrite normrM; exact: le_trans h ht.
  by rewrite (normal_top_cutoff_outer hj (ltW ht)) mul0r normr0.
apply: (@subgraph_cutoff_scalar_limit R h2 n f T phi
  (@subgraph_beta_height_top_test R h2 n phi j) (fun t => beta j.+1 t * t)
  (2*j.+1%:R) M hHyp hC' hB hBetaH (ltW hM) hK1).
move=> v hv.
exact: (@subgraph_beta_top_test_graph_actions R h2 n phi j v hv).2.
Qed.

End SubgraphBetaTestLimit.
