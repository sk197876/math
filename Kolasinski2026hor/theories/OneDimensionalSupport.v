(** Kolasiński, Theorem 10.8 and the one-dimensional case of
    Theorem 10.14. Allard and Almgren 3(2)--(4) give the countable
    straight arcs. The lower density on the support turns the
    remaining weight-null set into a Hausdorff-null set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSupport FiniteInnerSmoothSubmanifoldUP
  MetricDensities PartialFunctionUP HausdorffMeasure CoveringFamilyUP MetricClosedBalls.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement AllardLocalWeightRegularity
  AllardLocalFirstVariation.
From Allard1976 Require Import LocalStationaryStraightArcs StraightArcCountableCover StraightArcSmooth StationaryLocalDensity.
From MK2 Require Import SupportRectifiability SupportNullRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OneDimensionalSupport.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation eta := (@allard_local_total_first_variation R n 1 U V).
Local Notation S := (measure_support mu `&` U).
Local Notation smooth := (@is_euclidean_smooth_submanifold R n 1).

Theorem mk2_10_8_one_dimensional_straight_arc_cover :
  open U -> is_local_integral_varifold V -> eta U=0%E ->
  exists C : set (set X),
    countable C /\ (forall A, C A -> smooth A) /\
    measure_almost_included (@hausdorff_measure R X 1) S (\bigcup_(A in C) A) /\
    measure_almost_everywhere mu (\bigcup_(A in C) A).
Proof.
move=> open_U integral_V stationary.
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have [C [countable_C [arcs covered]]] :=
  @allard_almgren_3_local_stationary_straight_arc_carrier R n U V open_U integral_V stationary.
pose A := \bigcup_(B in C) B.
exists C; split; first exact countable_C.
split.
  move=> B in_C; have [x [y [a [r [different [_ [-> _]]]]]]] := arcs B in_C.
  exact: (allard_almgren_3_open_segment_patch_smooth_submanifold (metric_open_ball_open a r) different).
split.
  apply: (@mk2_10_8_support_null_remainder R n 1 U V A open_U is_V covered)=> z [support_z zU].
  have [c [d [at_z _]]] := @allard_almgren_3_local_density_lower_ball R n U V z open_U is_V stationary zU.
  exists c; split; last exact at_z.
  exact: (@allard_almgren_3_local_density_at_least_one_on_support R n U V z c open_U integral_V stationary zU support_z at_z).
have null_outside : mu (~` U)=0%E.
  exact: (@allard_local_weight_null_outside R n 1 U V _ is_V (fun _ hx => hx)).
have cover : (~` A) `<=` (U `\` A) `|` (~` U).
  by move=> z off; case: (pselect (U z))=> Uz; [left; split|right].
exact: (measure_null_subset measure_mu cover (measure_null_union measure_mu covered null_outside)).
Qed.

End OneDimensionalSupport.
