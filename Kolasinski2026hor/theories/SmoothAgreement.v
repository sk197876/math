(** Kolasiński, Lemma 10.10. Apply the finite-domain construction
    on an exhaustion by open balls. A sequence of balls with radii
    tending to infinity and error bounds tending to zero gives the
    countable family of smooth representatives. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanLebesgueCompactInner TopologicalBorel RadonMeasureUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionBasic RestrictedFunctionMeasurability
  MetricDensityZero MetricDensityZeroUnions NormRegularity.
From Santilli2019d Require Import ApproximateFunctionDifferentiability.
From MK2 Require Import SmoothAgreementFiniteDomain.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothAgreement.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R k).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (IP k)).
Local Notation Z := (inner_metric_space (IP l)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation LM := (@euclidean_lebesgue_is_measure R k).
Local Notation LR := (@euclidean_lebesgue_radon R k).
Variables (A : set X) (f : X -> Z).
Local Notation approximate D r a := (@santilli_2_3_approximately_differentiable R k l D f a r 0).

Local Lemma mk2_10_10_localise_approximate_differentiability (O : set X) r a :
  open O -> O a -> approximate A r a -> approximate (A `&` O) r a.
Proof.
move=> open_O Oa [k0 [l0 [alpha [density [P [degree_P [value_P [error_P _]]]]]]]].
have near_O : nbhs a O by move: open_O; rewrite openE=> near; exact: near a Oa.
have [d [d0 inside]] := (metricType_numDomainType.nbhs_mdistP a O).1 near_O.
have density_small : @santilli_2_3_density_zero R k (~` (A `&` O)) a.
  apply: (@metric_restricted_density_zero_local_mono R X k L _ (~` A) a LM _ density).
  by exists d; split=> // x close outside Ax; apply: outside; split=> //; exact: inside x close.
split=> //; split=> //; split=> //; split=> //.
exists P; split=> //; split; first by move=> [Aa _]; exact: value_P.
split; last by rewrite ltxx.
move=> _ epsilon epsilon0.
apply: (@metric_restricted_density_zero_subset R X k L _ _ a LM _ (error_P erefl epsilon epsilon0)).
by move=> x [[[Ax _] different] large]; split; first by split.
Qed.

Theorem mk2_10_10_countable_smooth_agreement :
  (0 < k)%N -> (0 < l)%N -> measure_measurable L A ->
  is_measure_measurable_function L (partial_function_total f) ->
  (forall r a, (0 < r)%N -> A a -> approximate A r a) ->
  exists g : nat -> E -> Y,
    (forall j, norm_class_all_orders (hN k) (hN l) setT (g j)) /\
    L (A `\` (\bigcup_j [set x : X | g j x = f x])) = 0%E.
Proof.
move=> k0 l0 A_measured f_measured at_x.
pose radius j : R := j.+1%:R.
pose O j := metric_open_ball (0:X) (radius j).
pose D j := A `&` O j.
have open_ball j : open (O j) := metric_open_ball_open _ _.
have D_measured j : measure_measurable L (D j).
  exact: (measure_measurable_intersection LM A_measured (euclidean_borel_measurable (open_borel_set (open_ball j)))).
have D_finite j : (L (D j) < +oo)%E.
  have into_closed : D j `<=` @metric_closed_ball R X (0:X) (radius j) by move=> x [_ near]; exact: ltW near.
  exact: le_lt_trans (measure_mono LM into_closed)
    (radon_compact_finite LR (@euclidean_closed_metric_ball_compact R k 0 (radius j))).
have approx_D j r a : (0 < r)%N -> D j a -> approximate (D j) r a.
  by move=> r0 [Aa near]; exact: (mk2_10_10_localise_approximate_differentiability (open_ball j) near (at_x r a r0 Aa)).
have radius0 j : 0 < radius j by rewrite /radius ltr0n.
have stage j := @mk2_10_10_smooth_agreement_on_finite_domain R k l (D j) f (radius j)^-1
  k0 l0 (D_measured j) (D_finite j) (measurable_function_for_restricted_measure LM (D j) f_measured)
  (approx_D j) (ltac:(by rewrite invr_gt0 radius0)).
have [K stage_K] := choice stage.
have [g data] := choice stage_K.
exists g; split; first by move=> j; have [_ _ _ smooth _] := data j; exact: smooth.
pose W := A `\` (\bigcup_j [set x : X | g j x = f x]).
have null j : L (W `&` O j) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative LM) andbT.
  apply/lee_addgt0Pr=> e e0; rewrite add0e.
  pose j' := maxn j (Num.bound e^-1).
  have radius_order : radius j <= radius j' by rewrite /radius ler_nat ltnS leq_maxl.
  have inv_e0 : 0 < e^-1 by rewrite invr_gt0.
  have large_radius : e^-1 < radius j'.
    apply: lt_le_trans (archi_boundP (ltW inv_e0)) _; rewrite /radius ler_nat.
    exact: leq_trans (leq_maxr _ _) (leqnSn _).
  have small : (radius j')^-1 < e.
    by rewrite -[e]invrK (@ltf_pV2 R _ _ (radius0 j') inv_e0).
  have [_ _ loss _ equal] := data j'.
  have cover : W `&` O j `<=` D j' `\` K j'.
    move=> x [[Ax no_chart] near]; split.
    - by split=> //; exact: lt_le_trans near radius_order.
    by move=> Kx; apply: no_chart; exists j'=> //; exact: equal x Kx.
  have small_E : (((radius j')^-1)%:E < e%:E)%E by rewrite lte_fin.
  exact: le_trans (measure_mono LM cover) (ltW (lt_trans loss small_E)).
have exhausts : W = \bigcup_j (W `&` O j).
  apply/seteqP; split=> x; last by move=> [j _ [Wx _]].
  move=> Wx; pose j := Num.bound (mdist (0:X) x).
  exists j=> //; split=> //.
  apply: lt_le_trans (archi_boundP (mdist_ge0 (0:X) x)) _.
  by rewrite /radius ler_nat leqnSn.
change (L W = 0%E).
by rewrite exhausts; apply: (measure_null_countable_union LM (countableP _))=> j _; exact: null.
Qed.

End SmoothAgreement.
