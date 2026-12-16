(** Menne (2009), proof of 2.5 by the variant of Allard's
    8.3, p. 256. The open-ball restriction is a whole-space
    rectifiable varifold. Restrict each carrier of Allard's
    rectifiable representation to the ball and use locality
    of its approximate tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  CoveringFamilyUP MetricClosedBalls RealMetricBackground LipschitzUP MetricSubsetBackground NormMetricScaleContinuity
  MetricPairDistance
  HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP MeasureRectifiableSubset MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward MeasureFiniteClosure MeasureSplit PartialFunctionUP MeasureAlmostUP BorelRegularMeasureUP TopologicalBorel
  NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardLocalVarifolds AllardSliceVariationStatement AllardSliceVariation
  AllardLocalIntegralCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialBallRectifiability.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HK := (@hausdorff_measure R X k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Variables (a : X) (r : R) (C : set X).
Local Notation B := (metric_open_ball a r).
Local Notation f := (fun x : X => (-N (x-a) : R^o)).
Local Notation slice := (allard_superlevel_varifold V f (-r)).
Local Notation W := (@allard_local_base_cut R n k U slice C).
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation tangent E := (@approximate_tangent_plane R n k (measure_restrict HK E)).

Theorem menne2009_2_5_radial_cut_rectifiable (c : nat -> R) (E : nat -> set X) :
  allard_local_varifold V -> compact C -> C `<=` U -> B `<=` interior C ->
  (forall i, 0 < c i) -> (forall i, E i `<=` U) ->
  (forall i, measure_measurable HK (E i)) ->
  (forall i, is_measure_m_rectifiable HK k (E i `&` C)) ->
  (forall A : set L, V A = nonnegative_sum [set: nat]
    (fun i => ((c i)%:E * @set_varifold R n k (E i) (inc @` A))%E)) ->
  is_rectifiable_varifold W /\
  varifold_weight W = measure_restrict (varifold_weight ambient) B.
Proof.
move=> is_V compact_C C_U B_int c0 E_U meas_E rect_E representation.
have B_C : B `<=` C by move=> x /B_int; exact: interior_subset.
have radialE x : f x = -mdist a x by rewrite inner_metric_distanceE -inner_normN opprB.
have continuous_f : continuous (f : X -> real_line_metric R).
  apply: (@metric_fixed_lipschitz_continuous R X (real_line_metric R) f 1 ler01)=> x y.
  rewrite real_line_metric_distanceE !radialE -opprB normrN mul1r.
  have compare := @metric_pair_distance_change_bound R X a x a y.
  by rewrite mdistxx add0r in compare; rewrite opprK addrC.
have sliceE : [set z : L | -r < f (inc z).1] = inc @^-1` (pi @^-1` B).
  by apply/seteqP; split=> z; rewrite /metric_open_ball /= radialE ltrN2.
have cutE (S : set GB) : W S = V (inc @^-1` (pi @^-1` B `&` S)).
  rewrite /allard_local_base_cut /allard_local_compact_cut /allard_superlevel_varifold
    /measure_pushforward /measure_restrict sliceE.
  congr V; apply/seteqP; split=> [z [hz [_ in_S]]|z [hz in_S]]; first by split.
  by split=> //; split; first exact: B_C.
split; last by apply: funext=> S; rewrite /varifold_weight /allard_local_to_ambient
  /measure_restrict /measure_pushforward cutE.
have slice_local := @slice_superlevel_local R n k U V f is_V (fun x _ => continuous_f x) (-r).
split; first exact: allard_local_base_cut_varifold slice_local compact_C C_U.
have measure_H := @hausdorff_measure_is_measure R X k.
have bor_H := @borel_regular_borel_measurable R X HK measure_H (@hausdorff_measure_borel_regular R X k).
have meas_B := bor_H _ (open_borel_set (@metric_open_ball_open R X a r)).
have meas_C := bor_H _ (closed_borel_set (compact_closed (@metric_hausdorff R X) compact_C)).
have rect_B i : @is_locally_rectifiable_set R n k (E i `&` B).
  split.
  - exact: (@measure_measurable_intersection R X HK measure_H (E i) B (meas_E i) meas_B).
  move=> J _; apply: measure_rectifiable_subset (rect_E i).
  by move=> x [[Ex Bx] _]; split; last exact: B_C.
exists c, (fun i => E i `&` B), (fun i => @set_varifold R n k (E i `&` B)); split=> //.
  by move=> i; exact: set_varifold_set_varifold (rect_B i).
move=> S; rewrite cutE representation.
congr (nonnegative_sum _ _); apply: funext=> i; congr (_ * _)%E.
have same_tangent := allard_tangent_plane_compact_part (meas_E i) meas_B meas_C B_int (rect_E i).2.
pose bad := (E i `&` B) `\` [set x | forall T, partial_function_graph (tangent (E i `&` B)) x T <->
  partial_function_graph (tangent (E i)) x T].
rewrite /set_varifold.
set P := set_varifold_preimage _ _.
set Q := set_varifold_preimage _ _.
have P_sub : P `<=` Q `|` bad.
  move=> x [Ex [T [tangent_E [w [Bw Sw] wx]]]].
  have Bx : B x by change (B (pi (inc w))) in Bw; rewrite wx in Bw.
  case: (pselect (forall T, partial_function_graph (tangent (E i `&` B)) x T <->
    partial_function_graph (tangent (E i)) x T))=> agrees; last by right.
  left; split; first by split.
  by exists T; split; [exact/agrees | rewrite -wx].
have Q_sub : Q `<=` P `|` bad.
  move=> x [[Ex Bx] [T [tangent_B Sx]]].
  case: (pselect (forall T, partial_function_graph (tangent (E i `&` B)) x T <->
    partial_function_graph (tangent (E i)) x T))=> agrees; last by right.
  left; split=> //; exists T; split; first exact/agrees.
  have Ux : (pi @^-1` U) (x, T) by exact: E_U i x Ex.
  by exists (SigSub (mem_set Ux)); split.
have null_bad : HK bad = 0%E := same_tangent.
have P_le := measure_binary_cover measure_H P_sub.
have Q_le := measure_binary_cover measure_H Q_sub.
rewrite null_bad adde0 in P_le; rewrite null_bad adde0 in Q_le.
by apply/le_anti/andP; split.
Qed.

End RadialBallRectifiability.
