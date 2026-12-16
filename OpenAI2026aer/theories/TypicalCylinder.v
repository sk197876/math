(** OpenAI (2026), proof of Theorem 1.1 and section 7. A single
    orthogonal splitting at the point suffices for all the scales
    and all the bounds in ce:new-typical. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric MetricClosedBalls MetricSubsetBackground MetricDensities
  EuclideanBallVolume MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalIntegralDensity AllardLocalFirstVariation AllardCompactnessStatement AllardRectifiableVarifolds.
From Menne2010 Require Import ApproximationStatement.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import TypicalPoints InitialCylinder LocalMassControl.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TypicalCylinder.
Variables (R : realType) (k l : nat).
Local Notation n := (k + l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation G := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B d := (@metric_closed_ball R (X d)).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation typical := (@aer_typical_point R n k U V).
Local Notation cylinder := (@aer_cylinder R k l).
Local Notation defect := (@aer_projected_defect R k l U V).

(** Source for [aer_initial_chart]: blueprint ce:new-typical,
    eq:ce:typical, eq:ce:cone and eq:ce:initialdefect.
    The base and vertical radii are equal before dilation. *)
Definition aer_initial_chart (a : X n) (Q : nat) (T : G)
    (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) : Prop :=
  (0 < Q)%N /\ menne_3_14_projections T p q /\
  @aer_plane_limit R n k U V a T Q /\
  forall eta : R, 0 < eta -> exists d, 0 < d /\ forall r, 0 < r <= d ->
    cylinder a p q r `<=` U /\
    (forall z, measure_support mu z -> cylinder a p q r z ->
      N l (q (z-a)) <= r/2 /\ N l (q (z-a)) <= eta * N k (p (z-a))) /\
    (forall x s, B n a r x -> 0 < s <= r ->
      (mu (B n x s) <= ((Q%:R+1) * omega * 2^+k * s^+k)%:E)%E) /\
    (forall s, 0 < s <= r ->
      (defect a p q Q r (B k 0%R s) <= (eta*s^+k)%:E)%E) /\
    forall e : R, 0 < e -> exists b, 0 < b /\ forall s, 0 < s <= b ->
      (defect a p q Q r (B k 0%R s) <= (e*s^+k)%:E)%E.

Hypotheses (open_U : open U) (integral_V : is_local_integral_varifold V)
  (stationary : variation U = 0%E).

(** Source for [aer_initial_chart_at_typical_point]: blueprint ce:new-typical.
    Choose coordinates along the approximate tangent plane. *)
Theorem aer_initial_chart_at_typical_point a :
  typical a -> exists Q T p q, aer_initial_chart a Q T p q.
Proof.
move=> [Ua [Q [T [Q0 [density [tangent [limit [_ small]]]]]]]].
have [p [q adapted]] := @mk2_adapted_projection_pair_exists R k l T.
have projections := mk2_8_2_projections_menne adapted.
exists Q, T, p, q; split=> //; split=> //; split=> // eta eta0.
have [b [b0 in_cylinder]] := @aer_initial_defect R k l U V a p q T projections
  open_U integral_V stationary Ua tangent Q small eta eta0.
have [c [c0 [_ cone]]] := @aer_support_cone R k l U V a p q T projections
  open_U integral_V stationary Ua tangent eta eta0.
have [d [d0 balls]] := aer_uniform_ball_mass open_U integral_V stationary Ua density.
exists (Num.min b (Num.min (c/2) d)); split; first by rewrite !lt_min b0 d0 divr_gt0.
move=> r; rewrite !le_min=> /andP[r0 /andP[rb /andP[rc rd]]].
have [inside [thin [bound zero]]] := in_cylinder r (andb_true_intro (conj r0 rb)).
have [_ mass] := balls r (andb_true_intro (conj r0 rd)).
split=> //; split; last by split=> //; split.
move=> z sz cz; split; first exact: thin z sz cz.
apply: (cone z sz _).2.
rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
apply: le_trans (@aer_horizontal_distance R k l a p q T projections z) _.
have step := lerD cz.1 cz.2.
by apply: le_trans step _; move: rc; rewrite ler_pdivlMr // mulr_natr mulr2n.
Qed.

(** Source for [aer_initial_charts_ae]: blueprint thm:main.
    The estimate on the projected defect holds for every prescribed
    error at the same set of points of full weight. *)
Theorem aer_initial_charts_ae :
  (0 < k)%N -> measure_almost_everywhere mu
    [set a | exists Q T p q, aer_initial_chart a Q T p q].
Proof.
move=> k0.
have dim : (0 < k <= n)%N by rewrite k0 leq_addr.
have typical_ae := @aer_typical_points_ae R n k U V dim open_U integral_V stationary.
apply: (measure_almost_everywhere_mono (local_varifold_weight_is_measure integral_V.1)
  _ typical_ae).
exact: aer_initial_chart_at_typical_point.
Qed.
End TypicalCylinder.
