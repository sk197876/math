(** Federer (1969), 4.5.9, p. 488. The smooth subgraph boundaries
    converge weakly along the chosen smoothing sequence because the
    mass of the subgraph volume error tends to zero locally. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric CurrentSpaces CurrentWeakSequenceLimit NormalCurrentsUP
  EuclideanLebesgueDimensions MeasureUP MeasurableFunctionUP
  SummableRealFunctionUP NormalTopSlab NormalTopSlabForm NormalTopCoefficient
  SubgraphCurrentStatement SubgraphCurrentHead SubgraphCurrentBoundary
  SubgraphSmoothingFunction SubgraphSmoothingSequence
  SubgraphSmoothingVolumeLimit SubgraphBoundaryWeakLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingWeakBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation res := (@subgraph_current_restriction R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation e := (@subgraph_smoothing_scale R).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).
Local Notation measurable f :=
  (is_measure_measurable_function Leb (real_total_integrand f)).

(** Source for [subgraph_smoothed_boundary_weak_limit]: the signed
    subgraph boundaries converge on every compact test as used in
    Federer 4.5.9, p. 488. Apply the local subgraph volume bound from
    the smoothing homotopy along the positive scales tending to zero. *)
Theorem subgraph_smoothed_boundary_weak_limit (f : Z -> R) (T : C)
    (u : nat -> Z -> R) :
  @subgraph_current_hypotheses R h2 n T f ->
  (forall i, measurable (u i)) -> (forall i, res (smooth T (e i)) (u i)) ->
  @is_current_weak_sequence_limit R h2 (n + 1) n setT hU
    (fun i => S (u i)) (S f).
Proof.
move=> [hf hRes hNorm] hm hu.
apply: (@subgraph_boundary_weak_limit R h2 n f u) => K hK eps hEps.
have [c [hc hBound]] := @subgraph_smoothing_compact_volume_bound
  R h2 n f T K hf hRes hNorm hK.
have hC : 0 < c + 1 := ltr_wpDl hc ltr01.
have [N hN] := @subgraph_smoothing_scale_limit R (eps / (c + 1))
  (divr_gt0 hEps hC).
exists N => i hi.
have he := @subgraph_smoothing_scale_positive R i.
have hVol := hBound (e i) (u i) he
  (@subgraph_smoothing_scale_unit_bound R i) (hm i) (hu i).
rewrite setUC in hVol.
apply: (le_lt_trans hVol); rewrite lte_fin.
have hProd := hN i hi; rewrite (ltr_pdivlMr _ _ hC) in hProd.
have hLe : c <= c + 1 by rewrite lerDl.
exact: (le_lt_trans (ler_wpM2l (ltW he) hLe) hProd).
Qed.

End SubgraphSmoothingWeakBoundary.
