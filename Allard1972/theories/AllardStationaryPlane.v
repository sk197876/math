(** Allard (1972), end of the proof of 5.3, p. 450.
    The common tangential plane fixes the full measure on the
    bundle. Its constant coefficient is the density at the origin. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume HausdorffMeasure HausdorffClosedCoverAgreement
  MetricDensities PositiveRadiusLimits PositiveRadiusLimitCongruence PositiveRadiusEventualCongruence
  BorelRegularMeasureUP TopologicalBorel RectifiableSetUP MeasureRectifiableSubset
  MeasureUP MeasureBasic MeasurePushforward MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureNullModification
  MeasureSupport RadonCarriedProperPushforward PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardLocalVarifolds AllardLocalFirstVariation AllardStationaryPlaneWeight
  AllardPlaneCarrier AllardPlaneDiskVolume AllardRectifiableVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryPlane.
Variables (R : realType) (n k : nat) (r : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation E := (R_n R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation U := (metric_open_ball (0:X) r).
Local Notation B := (@metric_closed_ball R X).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation W := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight W).
Local Notation eta := (@allard_local_total_first_variation R n k U V).

Lemma allard_5_3_plane_ball_rectifiable (T : GA) : (0 < k)%N ->
  @is_locally_rectifiable_set R n k (F T `&` U).
Proof.
move=> k0.
have on_plane := @allard_plane_carrier_rectifiable R n k T k0.
have measure_H := @hausdorff_measure_is_measure R X k.
have open_U := @metric_open_ball_open R X 0 r.
have measurable_U := borel_regular_open_measurable
  (@hausdorff_measure_borel_regular R X k) open_U.
split; first exact: (measure_measurable_intersection measure_H on_plane.1 measurable_U).
move=> C compact_C.
apply: (measure_rectifiable_subset _ (on_plane.2 C compact_C)).
by move=> x [[Fx _] Cx]; split.
Qed.

Theorem allard_5_3_of_homothety :
  (0 < k)%N -> 0 < r -> allard_local_varifold V -> eta U = 0%E -> (mu U < +oo)%E ->
  measure_support mu (0:X) ->
  (forall (b : X) u lambda, B b u `<=` U -> 0 < lambda < 1 ->
    mu (B (lambda *: b) (lambda*u)) = ((lambda^+k)%:E * mu (B b u))%E) ->
  measure_almost_everywhere_on mu U [set a : X | exists c : R,
    partial_function_graph (metric_density k mu) a c%:E /\ fine (mu U) <= c*alpha*r^+k] ->
  exists (T : GA) (d : R), [ /\ 0 < d,
    partial_function_graph (metric_density k mu) 0 d%:E &
    forall A : set L, V A = (d%:E * @set_varifold R n k (F T `&` U) (inc @` A))%E].
Proof.
move=> k0 r0 is_V stationary finite support_0 conical density.
have [T [d [d0 weight common]]] := @allard_5_3_weight_of_homothety R n k r V
  r0 is_V stationary finite support_0 conical density.
pose S := [set z : GB | z.2 = T /\ F T z.1].
pose graph (x : X) : GB := (x,T).
have measure_W := measure_pushforward_is_measure inc is_V.1.
have restrict_value (A : set L) : W (inc @` A) = V A.
  rewrite /allard_local_to_ambient /measure_pushforward.
  congr V; apply/seteqP; split=> z.
  - move=> [w hw equality]; have -> : z = w by apply: val_inj.
    exact: hw.
  - by move=> hz; exists z.
have rectifiable := allard_5_3_plane_ball_rectifiable T k0.
have result A : V A = (d%:E * @set_varifold R n k (F T `&` U) (inc @` A))%E.
  rewrite -(restrict_value A).
  have equal : W (inc @` A) = W (S `&` (inc @` A)).
    apply: (@measure_null_modification_value R GB W measure_W _ _ ((pi @^-1` U) `\` S) common).
    move=> z outside; split; last by move=> [_ hz].
    move=> hz; split=> //.
    apply: contrapT=> not_S; apply: outside; split=> //.
    by move: hz=> [w _ <-]; exact: set_valP w.
  rewrite equal.
  have carrying : W (S `&` (inc @` A)) = mu (graph @^-1` (inc @` A)).
    change (W (S `&` (inc @` A)) = W (pi @^-1` (graph @^-1` (inc @` A)))).
    have intersection : S `&` (inc @` A) = S `&` (pi @^-1` (graph @^-1` (inc @` A))).
      have graph_z z : S z -> graph (pi z) = z.
        case: z=> x P [same _].
        by change (P = T) in same; change ((x,T) = (x,P)); rewrite same.
      apply/seteqP; split=> z [Sz in_A]; split=> //.
      - by change ((inc @` A) (graph (pi z))); rewrite (graph_z z Sz).
      - by move: in_A; change ((inc @` A) (graph (pi z)) -> (inc @` A) z); rewrite (graph_z z Sz).
    rewrite intersection.
    symmetry; apply: (@measure_null_modification_value R GB W measure_W _ _ ((pi @^-1` U) `\` S) common).
    move=> z outside; split; last by move=> [_ hz].
    move=> hz; split=> //.
    apply: contrapT=> not_S; apply: outside; split=> //.
    change ((inc @` A) (graph (pi z))) in hz.
    move: hz=> [w _ equality].
    have same := congr1 pi equality.
    change (pi (inc w) = pi z) in same.
    by change (U (pi z)); rewrite -same; exact: set_valP w.
  rewrite carrying (allard_plane_varifold_graph rectifiable (@subIsetl X (F T) U)) /measure_pushforward /measure_restrict.
  have inside : graph @^-1` (inc @` A) `<=` U.
    move=> x [w _ equality].
    have same := congr1 pi equality.
    change (pi (inc w) = x) in same.
    by rewrite -same; exact: set_valP w.
  rewrite (weight _ inside); congr (d%:E * H _)%E.
  apply/seteqP; split=> x; [by move=> [Fx Ax]; split=> //; split=> //; exact: inside x Ax | by move=> [[Fx _] Ax]; split].
exists T, d; split=> //.
apply/metric_density_graph.
have eventual s : 0 < s < r -> metric_ball_density k mu (0:X) s = d%:E.
  move=> /andP [s0 sr].
  have inside : B (0:X) s `<=` U by move=> x hx; exact: le_lt_trans hx sr.
  have [_ disk] := allard_plane_disk_volume T s0.
  rewrite /metric_ball_density (weight _ inside) disk.
  have denominator := metric_ball_density_denominator_positive k s0.
  by rewrite inver ?(gt_eqF denominator) // -!EFinM -mulrA mulfV ?(gt_eqF denominator) ?mulr1.
have [up low] := @positive_radius_limits_eventual_congr R (metric_ball_density k mu (0:X))
  (fun _ => d%:E) r r0 eventual.
have [upper_constant lower_constant] := @positive_radius_limits_constant R d%:E.
by rewrite /lower_metric_density /upper_metric_density up low upper_constant lower_constant.
Qed.

End StationaryPlane.
