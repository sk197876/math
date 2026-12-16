(** Menne (2010), final argument of Lemma 3.11, pp. 385–386.
    The integer multiplicities of the stationary slices add to at
    least Q minus delta by the lower ball mass. Their disjoint
    offset discs carry this multiple of the same volume inside the
    union of cones, which has upper mass Q minus delta times that
    volume. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities
  NormMetricScaleContinuity MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP RadonMeasureUP RadonBorelRegularity
  TopologicalBorel BorelRegularMeasureUP PartialFunctionUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardPlaneCarrier AllardRectifiableSeries
  AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStatements MultilayerStationaryCone MultilayerSmallBallSum
  StationaryCentreBallMass FlatLayerStationaryBall ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerConeLimitContradiction.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation L x := [set y : X | P (y-x) = y-x].
Local Notation C s x z t := (@menne_cone_part R k l T s x z t).
Variables (F : {fset X}) (f : X -> X).
Local Notation U r := (\bigcup_(x in [set` F]) B x r).

Theorem menne_3_11_cone_stationary_limit_contradiction (V : set GB -> \bar R) (Q : nat) (delta s d t : R) :
  (0 < k)%N -> 0 < delta < 1 -> s < 1 -> 0 < t -> d+t <= 1 -> is_integral_varifold V ->
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  (forall x, x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x) ->
  (forall x, x \in F -> is_stationary_in V (B x 1) /\
    measure_almost_everywhere_on V (pi @^-1` B x 1) [set z : GB | z.2 = T]) ->
  (forall r, 0 < r <= 1 -> (((Q%:R-delta)*omega*r^+k)%:E <= varifold_weight V (U r))%E) ->
  (varifold_weight V (\bigcup_(x in [set` F]) C s x (f x) t) <= ((Q%:R-delta)*omega*t^+k)%:E)%E -> False.
Proof.
move=> k0 /andP[delta0 delta1] s1 t0 radius integral_V slope shifts stationary lower upper.
pose mu := varifold_weight V.
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
have ball_measurable x r : measure_measurable mu (B x r).
  exact: (@radon_open_measurable R X mu radon_mu _ (@metric_open_ball_open R X x r)).
have cone_inside x : x \in F -> C s x (f x) t `<=` B x 1.
  move=> Fx y [near _].
  have centre : mdist x (f x) <= d.
    by rewrite metric_sym inner_metric_distanceE; exact: (shifts x Fx).1.
  have triangle := metric_triangle x (f x) y.
  change (is_true (mdist x y < 1)); lra.
have local (i : F) : exists q : nat,
    mu (L (val i) `&` C s (val i) (f (val i)) t) =
      (q%:R%:E * @hausdorff_measure R X k (L (val i) `&` C s (val i) (f (val i)) t))%E /\
    exists e, 0 < e /\ forall r, 0 < r < e -> mu (B (val i) r) = (q%:R*(omega*r^+k))%:E.
  have [stationary_i plane_i] := stationary _ (valP i).
  have [q [e [e0 [density_q [_ small]]]]] := @menne_3_6_stationary_centre_ball_mass R k l T V
    (val i) 1 k0 ltr01 integral_V stationary_i plane_i.
  have [_ _ layer] := @menne_3_1_stationary_ball R k l V T (val i) 1 integral_V ltr01 stationary_i plane_i.
  have centre : B (val i) 1 (val i) by rewrite /metric_open_ball /mkset mdistxx ltr01.
  have [m [_ density_m mass]] := layer (val i) centre.
  have in_plane : L (val i) (val i) by rewrite /mkset subrr -hom_as_linearE linear0.
  have same := partial_function_single_valued density_q (density_m (val i) (conj centre in_plane)).
  exists q; split; last by exists e.
  rewrite same; apply: mass=> y [on_plane in_cone].
  split; last exact: on_plane.
  exact: cone_inside _ (valP i) _ in_cone.
have [theta values] := choice local.
have [e [e0 small_mass]] := @menne_3_6_small_ball_multiplicity_sum R X F k mu theta measure_mu
  (fun x r _ _ => ball_measurable x r) (fun i => (values i).2).
pose r := Num.min e 1/2.
have min0 : 0 < Num.min e 1 by rewrite lt_min e0 ltr01.
have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have near : r < Num.min e 1 by rewrite /r ltr_pdivrMr ?ltr0n //; lra.
move: near; rewrite lt_min=> /andP[re r1].
pose total := (\sum_(i : F) theta i)%N.
have lower_total : Q%:R-delta <= (total%:R : R).
  have mass := lower r (andb_true_intro (conj r0 (ltW r1))).
  rewrite -/mu (small_mass r (andb_true_intro (conj r0 re))) -mulrA lee_fin in mass.
  by move: mass; rewrite (ler_pM2r (@metric_ball_density_denominator_positive R k r r0)).
have measured_slice x : measure_measurable mu (L x `&` C s x (f x) t).
  have shift_cont : continuous (fun y : X => (y-x : X)).
    apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> u v.
    by rewrite !inner_metric_distanceE opprB addrA subrK mul1r.
  have closed_L : closed (L x).
    exact: (@preimage_closed X X (fun y : X => (y-x : X)) _ (fun y _ => shift_cont y)
      (@allard_plane_carrier_closed R n k T)).
  have open_C : open (C s x (f x) t).
    have -> : C s x (f x) t = B (f x) t `&` (fun y : X => (y-x : X)) @^-1`
        [set u : X | s*N u < N (P u)] by [].
    apply: openI (@metric_open_ball_open R X (f x) t) _.
    have open_plane : open [set u : X | s*N u < N (P u)].
      exact: menne_plane_cone_open T s.
    exact: (@continuousP X X (fun y : X => (y-x : X))).1 shift_cont _ open_plane.
  have measurable_L : measure_measurable mu (L x).
    exact: (@borel_regular_borel_measurable R X mu measure_mu (radon_borel_regular measure_mu radon_mu)
      (L x) (closed_borel_set closed_L)).
  have measurable_C : measure_measurable mu (C s x (f x) t) := radon_open_measurable radon_mu open_C.
  exact: (@measure_measurable_intersection R X mu measure_mu (L x) (C s x (f x) t) measurable_L measurable_C).
have cone_mass := @menne_3_11_stationary_central_cone_mass R k l T F f s t mu theta k0 s1 t0 measure_mu
  slope (fun x Fx => (shifts x Fx).2) (fun x _ => measured_slice x) (fun i => (values i).1).
have upper_total : (total%:R : R) <= Q%:R-delta.
  have comparison := le_trans cone_mass upper.
  by move: comparison; rewrite -mulrA lee_fin (ler_pM2r (@metric_ball_density_denominator_positive R k t t0)).
have total_Q : (total < Q)%N by rewrite -(@ltr_nat R); lra.
have integer_gap : (total%:R : R)+1 <= Q%:R by rewrite natr1 ler_nat.
lra.
Qed.

End MultilayerConeLimitContradiction.
