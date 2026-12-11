(** Allard (1972), 5.2(2)(a), p. 447. Equality in
    stationary monotonicity makes the nonnegative
    annular integrand vanish. On each smaller closed
    ball the radial vector belongs to the plane at
    almost every varifold point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  cardinality reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TensorUP MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanBallVolume MeasureUP MeasureBasic MeasurePushforward PartialFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureNonnegativeZero PartialExtendedOrderLoci SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardMonotonicityDensity AllardStationaryBallEquality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryRadialTangency.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation eta := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variable a : X.
Local Notation C := (metric_closed_ball a).
Local Notation B := (metric_open_ball a).
Local Notation P z := (set_val (z : GB).2 : Hom E E).
Local Notation idE := (hom_of_linear (linear_id E)).
Local Notation N := (inner_norm IP).
Local Notation radial := [set z : GB | P z (z.1-a) = (z.1-a : E)].

(** Allard (1972), 5.1(2), p. 445: equality of the
    normalised closed-ball mass with the centre density
    forces the radial tangency on that closed ball. *)
Lemma allard_5_1_2_tangency_of_equal_ball (t c : R) :
  open U -> allard_local_varifold V -> eta U = 0%E ->
  0 < t -> C t `<=` U -> partial_function_graph (metric_density k mu) a c%:E ->
  (t^+k)^-1 * fine (mu (C t)) = c*alpha ->
  measure_almost_everywhere_on ambient (pi @^-1` C t) radial.
Proof.
move=> open_U is_V stationary t0 C_U density balance.
have [d [density_d _ integral]] :=
  @allard_5_1_2 R n k U V a t open_U is_V stationary t0 C_U.
have dc : d = c := EFin_inj (partial_function_single_valued density_d density).
rewrite balance dc subrr in integral.
have measure_ambient := measure_pushforward_is_measure (set_val : L -> GB) is_V.1.
pose q := @allard_5_1_2_annulus R n k a 0 t.
have nonnegative : measure_almost_everywhere ambient (partial_extended_nonnegative_locus (real_total_integrand q)).
  apply: (measure_almost_everywhere_mono measure_ambient _ (measure_almost_everywhere_true measure_ambient)).
  move=> z _; exists (q z)%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin; exact: allard_5_1_2_annulus_ge0.
have zero := nonnegative_integral_zero_almost_equal measure_ambient integral nonnegative.
apply: (measure_null_subset measure_ambient _ zero)=> z [zt not_tangent].
move=> [v [graph value_v]]; apply: not_tangent.
have value0 : 0%E = v := value_v.
rewrite -value0 in graph.
have close : mdist a z.1 <= t := zt.
case: (ltP 0 (mdist a z.1))=> [distinct|same].
- have q_zero : (q z)%:E = 0%E := (real_total_integrand_graph q z 0%E).1 graph.
  have value : q z = 0 := EFin_inj q_zero.
  have factor : 0 < ((mdist a z.1)^+k.+2)^-1 by rewrite invr_gt0 exprn_gt0.
  have vanishes : (idE - P z) (z.1-a) = 0.
    apply/eqP; move/eqP: value.
    by rewrite /q /allard_5_1_2_annulus distinct close /= mulf_eq0 (gt_eqF factor) sqrf_eq0 inner_norm_eq0.
  have map_sub (v0 : E) : (idE - P z) v0 = idE v0 - P z v0.
    by apply/eqP; rewrite eq_sym subr_eq -hom_addE subrK.
  have identity (v0 : E) : idE v0 = v0 by [].
  move: vanishes; rewrite map_sub identity=> /eqP.
  by rewrite subr_eq0 eq_sym=> /eqP.
- have d0 : mdist a z.1 = 0 by apply/le_anti/andP; split=> //; exact: mdist_ge0.
  have equality : a = z.1 := @mdist_positivity R X a z.1 d0.
  change (P z (z.1-a) = z.1-a).
  by rewrite equality subrr linear0.
Qed.

Theorem allard_5_2_2_radial_on_closed_ball (r t c : R) :
  open U -> allard_local_varifold V -> eta U = 0%E ->
  0 < t < r -> B r `<=` U -> partial_function_graph (metric_density k mu) a c%:E ->
  (mu (B r) <= (c*alpha*r^+k)%:E)%E ->
  measure_almost_everywhere_on ambient (pi @^-1` C t) radial.
Proof.
move=> open_U is_V stationary trange inside density bound.
have [t0 tr] := andP trange.
have r0 := lt_trans t0 tr.
have C_U : C t `<=` U by move=> x hx; exact: inside x (le_lt_trans hx tr).
have balance := @allard_5_2_2_radial_mass_constant R n k U V a r c open_U is_V stationary
  r0 inside density bound t trange.
exact: (@allard_5_1_2_tangency_of_equal_ball t c open_U is_V stationary t0 C_U density balance).
Qed.

Lemma allard_radial_tangency_open_ball (r : R) :
  allard_local_varifold V -> 0 < r ->
  (forall t, 0 < t < r -> measure_almost_everywhere_on ambient (pi @^-1` C t) radial) ->
  measure_almost_everywhere_on ambient (pi @^-1` B r) radial.
Proof.
move=> is_V r0 tangent_closed.
have measure_ambient := measure_pushforward_is_measure (set_val : L -> GB) is_V.1.
pose t i := r - r/i.+2%:R.
have range_t i : 0 < t i < r.
  have inv_radius : r/i.+2%:R < r.
    by rewrite ltr_pdivrMr ?ltr0n // -[r in ltLHS]mulr1 ltr_pM2l ?ltr1n.
  have radius_positive : 0 < r/i.+2%:R by rewrite divr_gt0 ?ltr0n.
  by rewrite /t subr_gt0 inv_radius ltrBlDr ltrDl radius_positive.
have annulus_ae i := tangent_closed (t i) (range_t i).
apply: (measure_null_subset measure_ambient _
  (@measure_null_countable_union R GB nat ambient measure_ambient setT
    (fun i => (pi @^-1` C (t i)) `\` radial) (countableP _) (fun i _ => annulus_ae i))).
move=> z [zr bad].
have zr' : mdist a z.1 < r := zr.
have gap : 0 < r - mdist a z.1 by rewrite subr_gt0.
have [i eventually] := @allard_radius_sequence_small R r (r-mdist a z.1) (ltW r0) gap.
exists i=> //; split=> //.
have nearby := eventually i (leqnn i).
change (is_true (mdist a z.1 <= t i)).
rewrite /t lerBrDl.
by apply: ltW; move: nearby; rewrite ltrBrDr.
Qed.

Theorem allard_5_2_2_radial_tangency (r c : R) :
  open U -> allard_local_varifold V -> eta U = 0%E ->
  0 < r -> B r `<=` U -> partial_function_graph (metric_density k mu) a c%:E ->
  (mu (B r) <= (c*alpha*r^+k)%:E)%E ->
  measure_almost_everywhere_on ambient (pi @^-1` B r) radial.
Proof.
move=> open_U is_V stationary r0 inside density bound.
apply: (@allard_radial_tangency_open_ball r is_V r0)=> t range_t.
exact: (@allard_5_2_2_radial_on_closed_ball r t c open_U is_V stationary range_t inside density bound).
Qed.

End StationaryRadialTangency.
