(** Kolasiński, Lemma 9.21. Apply Menne (2012), 5.7(8), at
    exponent two. Compare the maximum relative height of the atoms
    with their matching distance from the repeated comparison value. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanRectangularAdjoint CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact
  MetricPairDistance LipschitzUP RealMetricBackground EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanBallVolume
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction BorelRegularMeasureUP RadonMeasureUP
  CountablyMeasurableBasic CountablyMeasurableUP RealNormUP NormMetric MeasurableFunctionUP
  TotalScalarLpUP RealPower ExtendedPositivePower.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import ApproximationStatement MultiplePoints MatchingMetric HeightLayerNorm.
From Menne2012 Require Import Lemma57HeightStatement HeightMeasurability.
From MK2 Require Import Section8LemmaSetting DecayRelativeHeightGraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightEstimate.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation M := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Local Notation L2 mu a := (total_scalar_lp_norm mu (2:R)%:E a).
Local Notation meas X mu g := (@is_measure_measurable_function R X
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu (total_scalar_function g)).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (mu : set (X n) -> \bar R) (H S : set (X n)) (r s L eta Gamma : R) (h : \bar R).
Variables (A : set (X k)) (f : X k -> M) (v : X k -> X l).
Local Notation D := (@metric_closed_ball R (X k) (0:X k) s).
Local Notation P := ((fun x : X k => (j x+i (v x) : X n)) @` D).
Local Notation C := (menne_cylinder T (j (0:X k)) s h).
Local Notation F := (D `&` A).
Local Notation base := (measure_restrict Leb F).
Local Notation captured := (measure_restrict mu (H `&` C)).
Local Notation small := (measure_restrict mu S).
Local Notation vert := (fun z : X n => (N l (q z-v (p z)) : real_line_metric R)).
Local Notation distance := (fun x : X k => menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation deficit := (Leb (D `\` A)).

Theorem mk2_9_21_vertical_height_norm_bound :
  (0 < Q)%N -> 0 < s -> s <= r -> 0 <= Gamma -> mk2_8_2_projections T p q ->
  is_measure mu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  S `<=` C -> mu (S `\` H) = 0%E ->
  is_metric_lipschitz_bound A f L ->
  (forall x y, D x -> D y -> mdist (v x) (v y) <= mdist x y) ->
  (deficit <= (eta*omega*s^+k)%:E)%E ->
  @menne2012_5_7_8_height_conclusion R k l Q T p q j A f mu H r L h i eta Gamma ->
  (L2 small vert <= (Gamma*Q%:R)%:E *
    (L2 base distance+extended_positive_power deficit (1/2+(k%:R)^-1)))%E.
Proof.
move=> Q0 s0 sr Gamma0 frame measure_mu regular_mu finite_mu inside carried lip_f lip_v holes menne.
have [inhabited support transport fibre [a [relative a_bound]]] :=
  @mk2_9_21_relative_height_on_comparison_graph R k l Q T p q s h A f v Q0 s0 frame lip_v.
have r0 := lt_le_trans s0 sr.
have origin : metric_open_ball (0:X k) r 0.
  change (mdist (0:X k) 0 < r); by rewrite mdistxx.
have radius : s <= r-N k 0 by rewrite inner_norm0 subr0.
have [lip_vert lip_a height] := menne (0:X k) s P origin s0 radius holes inhabited support transport vert a fibre relative.
have two : (1 <= (2:R)) by rewrite ler1n.
have two_E : ((1:R)%:E <= (2:R)%:E)%E by rewrite lee_fin.
have squared := height (2:R)%:E two_E.
have mu_B B := @borel_regular_borel_measurable R (X n) mu measure_mu regular_mu B.
have vert0 z : 0 <= vert z := inner_norm_nonnegative _ _.
have lip_S x y : S x -> S y -> `|vert x-vert y| <= Num.sqrt 2*mdist x y.
  by move=> Sx Sy; have b := lip_vert.2 x y (inside x Sx) (inside y Sy); rewrite real_line_metric_distanceE in b.
have meas_S := @menne_height_restricted_lipschitz_measurable R (X n) mu S vert (Num.sqrt 2)
  measure_mu mu_B (sqrtr_ge0 _) lip_S.
have lip_C x y : (H `&` C) x -> (H `&` C) y -> `|vert x-vert y| <= Num.sqrt 2*mdist x y.
  by move=> [_ Cx] [_ Cy]; have b := lip_vert.2 x y Cx Cy; rewrite real_line_metric_distanceE in b.
have meas_C := @menne_height_restricted_lipschitz_measurable R (X n) mu (H `&` C) vert (Num.sqrt 2)
  measure_mu mu_B (sqrtr_ge0 _) lip_C.
have count_mu B : measure_countably_measurable (measure_restrict mu B) setT.
  apply: finite_measurable_set_countably_measurable; first exact: measure_measurable_whole (measure_restrict_is_measure measure_mu B).
  by rewrite /measure_restrict setIT; exact: le_lt_trans (measure_mono measure_mu (subsetT B)) finite_mu.
have smaller : (L2 small vert <= L2 captured vert)%E.
  have compare (t : R) : 0 < t -> (small [set x | (t < vert x)%R] <= (1:R)%:E * captured [set x | (t < 1*vert x)%R])%E.
    move=> _; rewrite mul1e /measure_restrict.
    have same : [set x | t < 1*vert x] = [set x | t < vert x] by apply: funext=> x; rewrite /mkset mul1r.
    rewrite same.
    have cover : (S `&` [set x | t < vert x]) `<=` ((H `&` C) `&` [set x | t < vert x]) `|` (S `\` H).
      by move=> x [Sx high]; case: (pselect (H x))=> Hx; [left; split; [split; [exact: Hx|exact: inside]|]|right; split].
    have order := @measure_binary_cover R (X n) mu measure_mu _ _ _ cover.
    by rewrite carried adde0 in order.
  have order := @menne_height_norm_of_superlevels R (X n) (X n) small captured vert vert 2 1 1
    (measure_restrict_is_measure measure_mu S) (measure_restrict_is_measure measure_mu (H `&` C))
    (count_mu S) (count_mu (H `&` C)) meas_S meas_C vert0 vert0 two ltr01 ltr01 compare.
  by rewrite real_power_one_base mul1r mul1e in order.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have measure_base := measure_restrict_is_measure measure_Leb F.
have borel_Leb B := @borel_regular_borel_measurable R (X k) Leb measure_Leb (@euclidean_lebesgue_borel_regular R k) B.
have a_lip x y : F x -> F y -> `|a x-a y| <= Num.sqrt 2*(1+L)*mdist x y.
  by move=> Fx Fy; have b := lip_a.2 x y Fx Fy; rewrite real_line_metric_distanceE in b.
have a_meas := @menne_height_restricted_lipschitz_measurable R (X k) Leb F a _
  measure_Leb borel_Leb lip_a.1 a_lip.
have distance_lip x y : F x -> F y -> `|distance x-distance y| <= (L+Num.sqrt (Q%:R))*mdist x y.
  move=> [Dx Ax] [Dy Ay].
  have paired := @metric_pair_distance_change_bound R M (f x) (menne_repeated_point Q (v x))
    (f y) (menne_repeated_point Q (v y)).
  change (is_true (`|distance x-distance y| <= menne_matching_distance (f x) (f y) +
    menne_matching_distance (menne_repeated_point Q (v x)) (menne_repeated_point Q (v y)))) in paired.
  rewrite menne_matching_distance_repeated in paired.
  rewrite mulrDl; apply: le_trans paired _.
  exact: lerD (lip_f.2 x y Ax Ay) (ler_wpM2l (sqrtr_ge0 _) (lip_v x y Dx Dy)).
have distance_meas := @menne_height_restricted_lipschitz_measurable R (X k) Leb F distance _
  measure_Leb borel_Leb (addr_ge0 lip_f.1 (sqrtr_ge0 _)) distance_lip.
have finite_base : (base setT < +oo)%E.
  rewrite /measure_restrict setIT.
  apply: le_lt_trans (@measure_mono R (X k) Leb measure_Leb F D (fun x hx => hx.1)) _.
  exact: (@radon_compact_finite R (X k) Leb (@euclidean_lebesgue_radon R k) D
    (@euclidean_closed_metric_ball_compact R k (0:X k) s)).
have count_base := finite_measurable_set_countably_measurable (measure_measurable_whole measure_base) finite_base.
have distance0 x : 0 <= distance x := mdist_ge0 (f x) (menne_repeated_point Q (v x)).
have normalise : (L2 base a <= L2 base distance)%E.
  have compare (t : R) : 0 < t -> (base [set x | (t < a x)%R] <= (1:R)%:E * base [set x | (t < 1*distance x)%R])%E.
    move=> _; rewrite mul1e.
    apply: (@measure_mono R (X k) base measure_base [set x | (t < a x)%R] [set x | (t < 1*distance x)%R])=> x high.
    by rewrite /mkset mul1r; exact: lt_le_trans high (andP (a_bound x)).2.
  have order := @menne_height_norm_of_superlevels R (X k) (X k) base base a distance 2 1 1
    measure_base measure_base count_base count_base a_meas distance_meas
    (fun x => (andP (a_bound x)).1) distance0
    two ltr01 ltr01 compare.
  by rewrite real_power_one_base mul1r mul1e in order.
have gamma0 : (0 <= (Gamma*Q%:R)%:E)%E by rewrite lee_fin mulr_ge0 ?ler0n.
rewrite div1r.
exact: (le_trans smaller (le_trans squared (lee_wpmul2l gamma0 (leeD normalise (lexx _))))).
Qed.

End DecayRelativeHeightEstimate.
