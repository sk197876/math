(** Kolasiński, Lemma 9.10. Restriction to the open ball of
    radius 4r preserves the needed stationarity, density, and
    tilt data on the smaller sets. The support stays within the
    original support and the closed ball of radius 4r. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureSupport
  MeasureSupportUP MeasureSupportLaws MeasurePushforward SummableRealFunctionUP MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalVarifoldOpenRestriction AllardCompactnessStatement AllardLocalIntegralDensity AllardMonotonicityDensity.
From MK2 Require Import Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayOpenRestriction.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Variables (U : set X) (V : set (Loc U) -> \bar R) (r : R).
Local Notation O := (@metric_open_ball R X (0:X) (4*r)).
Local Notation B := (@metric_closed_ball R X (0:X) (4*r)).
Local Notation W := (@allard_local_open_restrict R n k U O V).
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (local_varifold_weight W).

Theorem mk2_9_10_open_ball_restriction :
  O `<=` U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  is_local_integral_varifold W /\
    @allard_local_total_first_variation R n k O W O = 0%E /\
    (measure_support nu `<=` measure_support mu `&` B) /\
    (forall S, S `<=` O -> nu S = mu S) /\
    (forall a b, O a -> partial_function_graph (metric_density k nu) a b <->
      partial_function_graph (metric_density k mu) a b) /\
    forall T S, S `<=` O -> mk2_squared_tilt T (allard_local_to_ambient W) S =
      mk2_squared_tilt T (allard_local_to_ambient V) S.
Proof.
move=> sub_O integral_V stationary.
have O_B : O `<=` B by move=> x near; exact: ltW near.
have open_O := @metric_open_ball_open R X 0 (4*r).
have integral_W := @allard_local_open_restrict_integral R n k U O sub_O open_O V integral_V.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have measure_nu := local_varifold_weight_is_measure integral_W.1.
have weight_le S : (nu S <= mu S)%E.
  have subset_S : S `&` O `<=` S by move=> z [].
  rewrite allard_local_open_restrict_weight.
  exact: (@measure_mono R X mu measure_mu _ _ subset_S).
have stationary_W : @allard_local_total_first_variation R n k O W O = 0%E.
  rewrite (@allard_local_open_restrict_variation R n k U O sub_O open_O V O integral_V.1 (@subset_refl X O)).
  exact: (allard_stationary_local_zero integral_V.1 stationary sub_O).
have support_W : measure_support nu `<=` measure_support mu `&` B.
  move=> x support_x.
  have positive := (measure_support_positive_neighborhood measure_nu (measure_support_specification nu) x).1 support_x.
  split.
  - apply/(measure_support_positive_neighborhood measure_mu (measure_support_specification mu) x).
    by move=> S open_S Sx; exact: lt_le_trans (positive S open_S Sx) (weight_le S).
  apply: contrapT=> off_B.
  have open_outside : open (~` B) := closed_openC (@metric_closed_ball_closed R X _ _).
  have empty : (~` B) `&` O = set0.
    apply/seteqP; split=> z; last by case.
    by move=> [not_B Oz]; exact: not_B (O_B z Oz).
  by move: (positive _ open_outside off_B); rewrite allard_local_open_restrict_weight empty (measure_empty measure_mu) ltxx.
split=> //; split=> //; split=> //.
split; first exact: allard_local_open_restrict_weight_agree.
split; first by move=> a b Oa; exact: allard_local_open_restrict_density.
move=> T S S_O.
rewrite /mk2_squared_tilt /measure_pushforward.
apply: (@allard_local_open_restrict_with_density R n k U O open_O V _ _ integral_V.1).
by move=> z Sz; exact: S_O z.1 Sz.
Qed.

Theorem mk2_9_10_open_restriction :
  B `<=` U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  is_local_integral_varifold W /\
    @allard_local_total_first_variation R n k O W O = 0%E /\
    (measure_support nu `<=` measure_support mu `&` B) /\
    (forall S, S `<=` O -> nu S = mu S) /\
    (forall a b, O a -> partial_function_graph (metric_density k nu) a b <->
      partial_function_graph (metric_density k mu) a b) /\
    forall T S, S `<=` O -> mk2_squared_tilt T (allard_local_to_ambient W) S =
      mk2_squared_tilt T (allard_local_to_ambient V) S.
Proof.
move=> B_U integral_V stationary.
exact: (mk2_9_10_open_ball_restriction (fun z near => B_U z (ltW near)) integral_V stationary).
Qed.

End DecayOpenRestriction.
