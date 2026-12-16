(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    Comparison of Hausdorff measure and weight on a compact subset
    of the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  HausdorffMeasure HausdorffSphericalComparison SphericalMetricDensityTheorems
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostBasic MeasureSupport
  RadonMeasureUP MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import StationaryDensity RegularityStatement.

From mathcomp Require Import ereal finmap.
From Federer Require Import CompactFiniteCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactSupportWeight.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R G (pi @^-1` U)) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

(** Source for [aer_compact_interior]: blueprint in:finish,
    paragraph preceding eq:in:highermoment. Enclose the compact
    part of the support in the interior of a larger compact set. *)
Lemma aer_compact_interior (K : set X) :
  open U -> compact K -> K `<=` U ->
  exists C O, [ /\ compact C, C `<=` U, open O, O `<=` C & K `<=` O ].
Proof.
move=> ou ck ku.
have [C [O [cc oo inc cover]]] := @open_set_compact_exhaustion R n U ou.
have [D _ sub] := @compact_open_finite_cover X nat [set: nat] O K ck
  (fun j _ => (oo j).1) (subset_trans ku cover).
pose i := \max_(j <- enum_fset D) j.
exists (C i), (O i); split.
- exact (cc i).1.
- exact (cc i).2.
- exact (oo i).1.
- exact (oo i).2.
move=> x /sub [j hj ox].
exact (inc j i (@leq_bigmax_seq _ _ xpredT id j hj isT) x ox).
Qed.

(** Source for [aer_compact_support_weight]: blueprint in:finish,
    paragraph preceding eq:in:highermoment. Apply Federer (1969),
    2.10.19(3), to the compact restriction, with density threshold
    one half. *)
Theorem aer_compact_support_weight (K A : set X) :
  open U -> is_local_integral_varifold V -> variation U = 0%E ->
  compact K -> K `<=` U -> A `<=` K -> A `<=` measure_support weight ->
  (((1/2:R)%:E)*H A <= weight A)%E.
Proof.
move=> open_U integral_V stationary ck ku sub sa.
have [C [O [compact_C C_U open_O O_C ko]]] := aer_compact_interior open_U ck ku.
have inside := subset_trans sub ko.
have support_A : A `<=` U `&` measure_support weight.
  by move=> x ax; split; [exact (ku _ (sub _ ax)) | exact (sa _ ax)].
have is_V := integral_V.1.
pose nu := varifold_weight (allard_local_base_cut V C).
have [measure_nu radon_nu] := allard_3_1 (allard_local_base_cut_varifold is_V compact_C C_U).
have agree B : B `<=` O -> nu B = weight B.
  by move=> B_O; exact: local_varifold_weight_base_cut (subset_trans B_O O_C).
have density_bound x : A x -> ((1 / 2 : R)%:E < upper_metric_density m nu x)%E.
  move=> xA; have Ox := inside x xA.
  have [Ux support_x] := support_A x xA.
  have [e e0 near_U] := (metricType_numDomainType.nbhs_mdistP x U).1
    (open_nbhs_nbhs (conj open_U Ux)).
  have e20 : 0 < e / 2 by rewrite divr_gt0.
  have e2e : e / 2 < e by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
  have small : metric_closed_ball x (e / 2) `<=` U.
    by move=> y hy; exact: near_U y (le_lt_trans hy e2e).
  have [c [density _ _]] := aer_2_1_density_closed_balls open_U integral_V stationary e20 small.
  have c1 := aer_2_1_support_density open_U integral_V stationary Ux support_x density.
  have at_c := (allard_density_local_agreement m open_O Ox agree c%:E).2 density.
  have [upper _] := (metric_density_graph _ _ _ _).1 at_c.
  rewrite upper lte_fin; apply: lt_le_trans _ c1.
  by rewrite ltr_pdivrMr // mul1r ltr1n.
have closed_measurable B : closed B -> measure_measurable nu B.
  by move=> closed_B; rewrite -(setCK B); exact: measure_measurable_complement
    (radon_open_measurable radon_nu (closed_openC closed_B)).
have bound : (((1 / 2 : R)%:E) * spherical_measure m A <= nu A)%E.
  apply: (radon_outer_greatest radon_nu)=> W open_W D_W.
  exact: (@federer_2_10_19_3 R X m nu A W (1 / 2)
    measure_nu closed_measurable open_W D_W density_bound).
rewrite (agree _ inside) in bound.
have cp : (0 <= (1/2:R)%:E)%E by rewrite lee_fin divr_ge0 ?ler0n.
exact (le_trans (lee_wpmul2l cp (@hausdorff_measure_le_spherical_measure R X m A)) bound).
Qed.

End CompactSupportWeight.
