(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–389.
    The central layers account for precisely Q copies of the
    cone volume. An additional layer in a unit ball consumes
    at most the remaining 1-delta_2 copies. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal
  topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom NormMetricScaleContinuity MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureFiniteAdditivity MeasureSupport MeasureAlmostUP
  RadonMeasureUP RadonBorelRegularity TopologicalBorel BorelRegularMeasureUP PartialFunctionUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardPlaneCarrier AllardRectifiableSeries
  AllardOrthogonalComplement AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStatements MultilayerStationaryCone MultilayerSmallBallSum
  StationaryCentreBallMass FlatLayerStationaryBall MultilayerMovingConeMass MultilayerAdditionalDisk MultilayerParallelDisks.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerStationaryHeightGap.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variables (T : projection_grassmann R n k) (V : set GB -> \bar R).
Local Notation P := (set_val T : Hom E E).
Local Notation Pperp := (orthogonal_projector_perp P).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation L x := [set y : X | P (y-x) = y-x].
Local Notation C s x z t := (@menne_cone_part R k l T s x z t).
Local Notation mu := (varifold_weight V).
Variable (F : {fset X}) (f : X -> X).
Local Notation U r := (\bigcup_(x in [set` F]) B x r).

Theorem menne_3_12_stationary_height_gap (Q : nat) (delta1 delta2 s d t lambda : R) :
  (0 < k)%N -> 0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s < 1 ->
  @menne_3_12_lambda R k delta2 s lambda -> 0 < t -> d+t <= 1 -> is_integral_varifold V ->
  (forall x y, x \in F -> y \in F -> P (y-x) = 0) ->
  (forall x, x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x) ->
  (forall x, x \in F -> is_stationary_in V (B x 1) /\
    measure_almost_everywhere_on V (pi @^-1` B x 1) [set z : GB | z.2 = T]) ->
  (forall r, 0 < r <= 1 -> (((Q%:R-delta1)*omega*r^+k)%:E <= mu (U r))%E) ->
  (mu (\bigcup_(x in [set` F]) C s x (f x) t) <= ((Q%:R+1-delta2)*omega*t^+k)%:E)%E ->
  exists theta : F -> nat,
    (\sum_(i : F) theta i = Q)%N /\
    (forall i : F, forall A : set X, A `<=` B (val i) 1 `&` L (val i) ->
      mu A = (((theta i)%:R)%:E * H A)%E) /\
    forall x y, x \in F -> B x 1 y -> measure_support mu y ->
      (forall z, z \in F -> ~ L z y) -> N (Pperp (y-x)) < t -> lambda*t <= N (Pperp (y-x)).
Proof.
move=> k0 /andP[d10 d11] /andP[d20 d21] s_range lambda_condition t0 limit integral_V same shifts stationary lower upper.
have [measure_mu radon_mu] := allard_3_1 integral_V.1.
have [_ s1] := andP s_range.
have B_measurable x r : measure_measurable mu (B x r).
  exact: (@radon_open_measurable R X mu radon_mu _ (@metric_open_ball_open R X x r)).
have cone_inside x : x \in F -> C s x (f x) t `<=` B x 1.
  move=> Fx y [near _].
  have centre : mdist x (f x) <= d by rewrite metric_sym inner_metric_distanceE; exact: (shifts x Fx).1.
  have triangle := metric_triangle x (f x) y.
  change (is_true (mdist x y < 1)); lra.
have transverse x y : x \in F -> y \in F -> N (P (y-x)) <= 0*N (y-x).
  by move=> Fx Fy; rewrite (same x y Fx Fy) inner_norm0 mul0r.
have L_measurable x : measure_measurable mu (L x).
  apply: (@borel_regular_borel_measurable R X mu measure_mu (radon_borel_regular measure_mu radon_mu)).
  apply: closed_borel_set.
  have shift_cont : continuous (fun y : X => (y-x : X)).
    apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> u v.
    by rewrite !inner_metric_distanceE opprB addrA subrK mul1r.
  exact: (@preimage_closed X X (fun y : X => (y-x : X)) _ (fun y _ => shift_cont y)
    (@allard_plane_carrier_closed R n k T)).
pose A x := L x `&` C s x (f x) t.
have A_measurable x : measure_measurable mu (A x).
  apply: (@measure_measurable_intersection R X mu measure_mu); first exact: L_measurable.
  exact: (radon_open_measurable radon_mu (@menne_3_11_cone_open R k l T s x (f x) t)).
have local (i : F) : exists q : nat,
    (forall D : set X, D `<=` B (val i) 1 `&` L (val i) -> mu D = (q%:R%:E * H D)%E) /\
    exists e, 0 < e /\ forall r, 0 < r < e -> mu (B (val i) r) = (q%:R*(omega*r^+k))%:E.
  have [stationary_i plane_i] := stationary _ (valP i).
  have [q [e [e0 [density_q [_ small]]]]] := @menne_3_6_stationary_centre_ball_mass R k l T V
    (val i) 1 k0 ltr01 integral_V stationary_i plane_i.
  have [_ _ layer] := @menne_3_1_stationary_ball R k l V T (val i) 1 integral_V ltr01 stationary_i plane_i.
  have centre : B (val i) 1 (val i) by rewrite /metric_open_ball /mkset mdistxx ltr01.
  have [m [_ density_m mass]] := layer (val i) centre.
  have in_plane : L (val i) (val i) by rewrite /mkset subrr -hom_as_linearE linear0.
  have equal := partial_function_single_valued density_q (density_m (val i) (conj centre in_plane)).
  by exists q; split; [rewrite equal | exists e].
have [theta values] := choice local.
pose total := (\sum_(i : F) theta i)%N.
have [e [e0 small_mass]] := @menne_3_6_small_ball_multiplicity_sum R X F k mu theta measure_mu
  (fun x r _ _ => B_measurable x r) (fun i => (values i).2).
pose r := Num.min e 1/2.
have min0 : 0 < Num.min e 1 by rewrite lt_min e0 ltr01.
have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have near : r < Num.min e 1 by rewrite /r ltr_pdivrMr ?ltr0n //; lra.
move: near; rewrite lt_min=> /andP[re r1].
have lower_total : Q%:R-delta1 <= (total%:R : R).
  have mass := lower r (andb_true_intro (conj r0 (ltW r1))).
  by move: mass; rewrite (small_mass r (andb_true_intro (conj r0 re))) -mulrA lee_fin
    (ler_pM2r (@metric_ball_density_denominator_positive R k r r0)).
have cone_value (i : F) : mu (A (val i)) = ((theta i)%:R*(omega*t^+k))%:E.
  have inside : A (val i) `<=` B (val i) 1 `&` L (val i).
    move=> y [on_plane in_cone]; split=> //; exact: (cone_inside _ (valP i) _ in_cone).
  by rewrite (values i).1 // /A (menne_3_11_cone_slice_volume k0 s1 t0 (shifts _ (valP i)).2) EFinM.
pose W := \bigcup_(x in [set` F]) A x.
pose C_all := \bigcup_(x in [set` F]) C s x (f x) t.
have W_C : W `<=` C_all by move=> y [x Fx [_ Cx]]; exists x.
have W_value : mu W = ((total%:R : R)*(omega*t^+k))%:E.
  rewrite /W (@measure_finite_disjoint_additivity R X X mu measure_mu A F (fun x _ => A_measurable x)) ?big_seq_fsetE; last first.
    move=> x y Fx Fy different z [Lx _] [Ly _].
    exact: (menne_3_11_disjoint_central_layers ltr01 different (transverse x y Fx Fy) Lx Ly).
  under eq_bigr do rewrite cone_value.
  by rewrite sumEFin -big_distrl -natr_sum.
have positive_volume := @metric_ball_density_denominator_positive R k t t0.
have upper_total : (total%:R : R) <= Q%:R+1-delta2.
  have bound := le_trans (measure_mono measure_mu W_C) upper.
  by move: bound; rewrite W_value -!mulrA lee_fin (ler_pM2r positive_volume).
have total_Q : total = Q.
  apply/eqP; rewrite eqn_leq; apply/andP; split.
  - rewrite leqNgt; apply/negP=> above.
    have integer : Q%:R+1 <= (total%:R : R) by rewrite natr1 ler_nat.
    have strict : (Q%:R+1-delta2 : R) < Q%:R+1 by rewrite ltrBlDr ltrDl.
    by move: (lt_le_trans (le_lt_trans upper_total strict) integer); rewrite ltxx.
  - rewrite leqNgt; apply/negP=> below.
    have integer : (total%:R : R) <= Q%:R-1 by rewrite lerBrDr natr1 ler_nat.
    have strict : (Q%:R-1 : R) < Q%:R-delta1 by rewrite ltrBlDr -addrA ltrDl addrC subr_gt0.
    by move: (lt_le_trans (le_lt_trans integer strict) lower_total); rewrite ltxx.
exists theta; split=> //; split; first by move=> i; exact: (values i).1.
move=> x y Fx near support_y outside height_t.
pose D := L y `&` C s x (f x) t.
have [stationary_x plane_x] := stationary x Fx.
have [_ _ layer] := @menne_3_1_stationary_ball R k l V T x 1 integral_V ltr01 stationary_x plane_x.
have [m [m_pos _ m_weight]] := layer y near.
have m1 : 1 <= (m%:R : R).
  change (is_true ((1%N)%:R <= (m%:R:R))); rewrite ler_nat.
  exact: m_pos.1 support_y.
have inside : D `<=` B x 1 `&` L y.
  move=> w [on_plane in_cone]; split=> //; exact: (cone_inside x Fx w in_cone).
have D_C : D `<=` C_all by move=> w [_ in_cone]; exists x.
have disjoint w : D w -> W w -> False.
  move=> [Ly _] [z Fz [Lz _]].
  apply: (outside z Fz).
  apply/(@menne_3_12_parallel_plane_normal_coordinate R n k T z y).
  by rewrite -((@menne_3_12_parallel_plane_normal_coordinate R n k T y w).1 Ly)
    ((@menne_3_12_parallel_plane_normal_coordinate R n k T z w).1 Lz).
have D_measurable : measure_measurable mu D.
  apply: (@measure_measurable_intersection R X mu measure_mu); first exact: L_measurable.
  exact: (radon_open_measurable radon_mu (@menne_3_11_cone_open R k l T s x (f x) t)).
have union_inside : D `|` W `<=` C_all by move=> w [inside_D|inside_W]; [exact: D_C | exact: W_C].
have residual := le_trans (measure_mono measure_mu union_inside) upper.
rewrite (measure_disjoint_union D_measurable disjoint) W_value total_Q in residual.
have remnant : (H D <= ((1-delta2)*omega*t^+k)%:E)%E.
  have nonneg := measure_nonnegative (@hausdorff_measure_is_measure R X k) D.
  have dom : (H D <= mu D)%E.
    by rewrite (m_weight D inside) -{1}(mul1e (H D)); apply: lee_wpmul2r=> //; rewrite lee_fin.
  have bound := le_trans (leeD dom (lexx _)) residual.
  have rhs : (Q%:R+1-delta2)*omega*t^+k = (1-delta2)*omega*t^+k+Q%:R*(omega*t^+k) by ring.
  by move: bound; rewrite rhs EFinD leeD2rE.
have height0 : 0 < N (Pperp (y-x)).
  rewrite inner_norm_gt0; apply/eqP=> kernel; apply: (outside x Fx).
  change (P (y-x) = y-x); symmetry; apply/eqP.
  by move: kernel; rewrite orthogonal_projector_perpE=> /eqP; rewrite subr_eq0.
exact: (@menne_3_12_additional_disk_height R k l T x (f x) y s delta2 lambda t k0 s_range
  lambda_condition (shifts x Fx).2 (andb_true_intro (conj height0 height_t)) remnant).
Qed.

End MultilayerStationaryHeightGap.
