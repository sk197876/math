(** Kolasiński, Lemmas 9.3, 9.4 and 9.17. Transfer the
    projected tilt superlevel to the Borel tangent field used
    in the integral. The projection of the exceptional part
    of the carrier is Lebesgue null. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  EuclideanHausdorffLebesgue HausdorffMeasure LipschitzUP NullLipschitzArea MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction PartialFunctionUP PartialFunctionBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayProjectedTiltRepresentative.
Variables (R : realType) (m n : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Variables (p : X n -> X m) (C : set (X n)) (E : set (X m)) (t : X n -> GA).
Variables (tilt : GB -> R) (r K : R).
Local Notation tangent := (@approximate_tangent_plane R n m (measure_restrict H C)).
Local Notation A := [set z | partial_function_graph tangent z (t z)].
Local Notation witness := [set z | C z /\ exists S, partial_function_graph tangent z S /\ r < K*tilt (z,S)].
Local Notation chosen := (C `&` [set z | r < K*tilt (z,t z)]).

Theorem mk2_9_17_projected_tilt_in_measurable_tangents :
  is_metric_lipschitz_bound setT p 1 -> measure_almost_everywhere (measure_restrict H C) A ->
  Leb (E `\` (p @` witness))=0%E -> Leb (E `\` (p @` chosen))=0%E.
Proof.
move=> lips good missing.
have LM := euclidean_lebesgue_is_measure R m.
have projected_null : Leb (p @` (C `\` A))=0%E.
  rewrite -(euclidean_hausdorff_spherical_lebesgue (p @` (C `\` A))).1.
  exact: (null_hausdorff_lipschitz_image lips good).
apply: (measure_null_subset LM _ (measure_null_union LM missing projected_null))=> x [Ex avoid].
case: (pselect ((p @` witness) x))=> incoming; last by left; split.
right.
have [z [Cz [S [tangent_S large]]] at_x] := incoming.
exists z; last exact at_x.
split; first exact Cz.
move=> at_z; apply: avoid; exists z; last exact at_x.
have same := partial_function_single_valued tangent_S at_z.
split; first exact Cz.
by change (is_true (r < K*tilt (z,t z))); rewrite -same.
Qed.

End DecayProjectedTiltRepresentative.
