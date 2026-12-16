(** Menne (2010), proof of Lemma 3.15(3), p. 394.
    The projection of the bad set has Lebesgue measure at most its
    varifold weight. The Hausdorff comparison on the open domain
    is obtained by summing the comparisons on compact cuts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricDensities HausdorffMeasure EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  HausdorffLipschitzImages LipschitzUP AdmissibleDeformationRectifiableLocal TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction MeasureIndexedCover MeasureCountableAdditivity
  RadonMeasureUP NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalIntegralCut AllardLocalVarifoldOpenRestriction
  AllardLocalWeightRegularity AllardLocalIntegralDensity.
From Menne2012 Require Import Approximation315CoareaCompact.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadProjection.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pt := (@grassmann_bundle_point R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pt @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).

(** Source for [menne_3_15_bad_projection]: Menne (2010), 3.15(3),
    p. 394. Apply the Hausdorff comparison to the positive-density
    bad set and use the Lipschitz bound of its projection. *)
Theorem menne_3_15_bad_projection (B : set X) (p : X -> Y) :
  open U -> is_local_integral_varifold V -> borel_set B -> B `<=` U ->
  (forall x, B x -> (0 < upper_metric_density k mu x)%E) ->
  is_metric_lipschitz_bound setT p 1 ->
  (Leb (p @` B) <= mu B)%E.
Proof.
move=> open_U integral_V borel_B B_U positive_B lip.
have measure_H := @hausdorff_measure_is_measure R X k.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have borel_mu := allard_local_weight_borel_measurable integral_V.1.
have [K [O [F [K_laws O_laws F_laws disjoint cover]]]] :=
  @menne_3_15_compact_partition R n U B open_U borel_B B_U.
have bound i : (H (F i) <= mu (F i))%E.
  have [compact_K K_U] := K_laws i.
  have [open_O O_K] := O_laws i.
  have [_ [F_O F_B]] := F_laws i.
  pose W := allard_local_base_cut V (K i).
  pose tau := varifold_weight W.
  have integral_W := allard_local_integral_cut open_U compact_K K_U integral_V.
  have [_ radon_tau] := allard_3_1 integral_W.1.
  have finite_cut : (tau (K i) < +oo)%E.
    exact: (@radon_compact_finite R X tau radon_tau (K i) compact_K).
  have agree E : E `<=` K i -> tau E = mu E.
    by move=> E_K; rewrite /tau /W allard_local_base_cut_weight (setIidl E_K).
  have finite_W : (tau setT < +oo)%E.
    move: finite_cut; rewrite /tau /W !allard_local_base_cut_weight setTI.
    by rewrite setIid.
  have restricted : measure_restrict tau (O i) = measure_restrict mu (O i).
    apply: funext=> E; apply: agree=> x [Ox _].
    exact: O_K x Ox.
  rewrite -(agree (F i) (subset_trans F_O O_K)).
  apply: (@allard_integral_hausdorff_weight_bound R n k W (F i) integral_W finite_W).
  move=> x Fx; have Ox := F_O x Fx.
  have [local_tau _] := @metric_density_open_restrict R X k tau (O i) x open_O Ox.
  have [local_mu _] := @metric_density_open_restrict R X k mu (O i) x open_O Ox.
  by rewrite -local_tau restricted local_mu; exact: positive_B x (F_B x Fx).
have comparison : (H B <= mu B)%E.
  rewrite cover (measure_sequence_disjoint_additivity measure_mu
    (fun i => borel_mu (F i) (F_laws i).1) disjoint).
  apply: le_trans (@measure_indexed_cover R X nat H measure_H
    (\bigcup_i F i) setT F (countableP setT) (fun _ hx => hx)) _.
  by apply: nonnegative_sum_mono=> i _; exact: bound i.
rewrite -(euclidean_hausdorff_spherical_lebesgue (p @` B)).1.
apply: le_trans _ comparison.
have h := @hausdorff_positive_lipschitz_image_bound R X Y p 1 k
  (ltr01 : 0 < (1 : R)) lip B.
by move: h; rewrite expr1n mul1e.
Qed.

End BadProjection.
