(** Federer (1969), 4.5.9 (1), proof on p. 486. For the univalent
    Lipschitz graph of the modified function, the Jacobian measure and
    Hausdorff measure of graph images agree on every set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  TopologicalBorel ContinuousBorelPreimages HausdorffMeasure
  HausdorffClosedCoverAgreement
  EuclideanLebesgueDimensions EuclideanNoncenteredVitali
  EuclideanJacobianMeasurable JacobianDensityMeasure DensityBorelRegular
  BorelRegularMeasureUP MeasureUP MeasureBasic MeasureIntegralUniqueness
  SubgraphGraphMap SubgraphLipschitzModification SubgraphMassChart
  SubgraphMassArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassAreaMeasure.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IX :=
  (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation gt r := (subgraph_graph_map
  (subgraph_lipschitz_modification f r) : IZ -> IX).

(** Source for [subgraph_mass_area_measure]: the 3.2.3 identity in the
    proof of Federer 4.5.9 (1), p. 486, holds for all set values of the
    local graph measures. Use Borel hulls for both measures (2.2.3,
    p. 61) to extend the equality from Lebesgue measurable sets
    (supplied proof detail). *)
Lemma subgraph_mass_area_measure r (hr : 0 < r) (C : set IZ) :
  H (gt r @` C) = euclidean_jacobian_measure (gt r) C.
Proof.
pose nu := euclidean_jacobian_measure (gt r).
have hG := subgraph_modification_metric_lipschitz hLip hr.
have hGc : continuous (gt r).
  exact: metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hG).
have hH := @hausdorff_measure_is_measure R IX n.
have hHr := @hausdorff_measure_borel_regular R IX n.
have hm := euclidean_jacobian_measure_is_measure hG.
have hnu : @is_borel_regular_measure R IZ nu.
  exact: (@density_is_borel_regular R IZ Leb nu _
    (@euclidean_lebesgue_derivation_class R n)
    (euclidean_jacobian_measure_laws (gt r))
    (extended_euclidean_jacobian_measurable hG)
    (euclidean_jacobian_nonnegative_almost hG)).
have eMeas D : measure_measurable Leb D -> H (gt r @` D) = nu D.
  move=> hD.
  have hArea := @subgraph_mass_area R n f hLip r hr D hD.
  have hInt := @euclidean_jacobian_measure_integral R n (n + 1)
    (gt r) D hG hD.
  exact: (measure_integral_unique hArea hInt).
have eBorel (D : set IZ) : borel_set D -> H (gt r @` D) = nu D.
  move=> hD; apply: eMeas.
  exact: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R n)
    (euclidean_lebesgue_borel_regular R n) hD).
change (H (gt r @` C) = nu C).
apply/eqP; rewrite eq_le; apply/andP; split.
- have [D [hCD [hD eD]]] := borel_regular_cover hnu C.
  rewrite eD -eBorel //.
  apply: (measure_mono hH) => _ [x hx <-].
  by exists x => //; exact: hCD x hx.
- have [D [hCD [hD eD]]] := borel_regular_cover hHr (gt r @` C).
  have hsub : C `<=` gt r @^-1` D.
    by move=> x hx; apply: hCD; exists x.
  apply: le_trans (measure_mono hm hsub) _.
  change (nu (gt r @^-1` D) <= H (gt r @` C))%E.
  rewrite -(eBorel _ (continuous_borel_preimage hGc hD)).
  rewrite eD; apply: (measure_mono hH) => _ [x hx <-].
  exact: hx.
Qed.

End SubgraphMassAreaMeasure.
