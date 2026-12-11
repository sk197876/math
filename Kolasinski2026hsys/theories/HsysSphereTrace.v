(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), third paragraph: the approximately
    continuous representative ũ of u and its continuity on almost all
    spheres.

    "Let ũ be the approximately continuous representative of u: if
    x ∈ U and u has an approximate limit at x, see [Fed69, 2.9.12], then
    ũ(x) is this limit. By [GMS98, Chap. 2, Sec. 4.3, Lemma 1] with
    p = n, applied to the maps sending x ∈ U onto (u(x) • e_i) e_1 ∈ R^n
    for i ∈ {1, …, n+1}, the map ũ is defined and continuous on
    ∂U(0, t) for L^1 almost all t ∈ J. Moreover u(x) = ũ(x) for L^n
    almost all x ∈ U by [Fed69, 2.9.13]."

    Approximate limits are those of Federer 2.9.12, p. 158, with respect
    to L^n and the centred closed balls of 3.1.2, p. 212
    ([hsys_approximate_limit]). The representative ũ is not defined as
    a global object: every statement below holds for each map ũ whose
    value at x is the approximate limit of u at x whenever this limit
    exists, and such a map exists by the axiom of choice
    ([hsys_approximate_representative]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From mathcomp Require Import lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP HilbertFormCompactness
  InnerMetric HomInner EuclideanHomInnerCharts ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasurableFunctionUP BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP BVCurveMeasurable EuclideanLebesgueDimensions
  LebesgueScalarMeasure CenteredBallRelations MeasureApproximateLimitUP
  ApproximateLimitUniqueness EuclideanApproximateContext
  ApproximateLimitComposition ApproximateLimitGraphEquivalence
  ScalarSourceEuclideanApproximateCoordinates EuclideanCoordinateTopology
  SphereIntegralParametric RealPower MeasurableApproximateContinuity
  CountableOpenBaseUP CountableBaseDenseSet InnerSpaceCountableBase.
From GT2001 Require Import WeakDerivative SobolevVectorMaps
  PotentialMorreyMollification.
From Giaquinta1998 Require Import GmsLebesgueDecay GmsLemma1.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysSphereValues HsysSphereTestStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Representative.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation MT := [the metricType R of T].
Local Notation CB := (@centered_closed_ball_relation R MT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation J := (@hsys_interval_J R).

(** Source for [hsys_approximate_limit]: Federer 2.9.12, p. 158, with
    the centred closed balls of 3.1.2, p. 212 (the derivation context of
    2.8.18 and 2.9.1): y is the approximate limit of u at x with respect
    to L^n. *)
Definition hsys_approximate_limit (u : X -> Z) (x : X) (y : Z) : Prop :=
  is_measure_approximate_limit (Leb : set MT -> \bar R) CB
    (partial_function_total (u : T -> TZ)) x y.

(** Source for [hsys_approximate_representative]: Kolasiński (2026),
    proof of 3.6, third paragraph: there is a map ũ such that ũ(x) is
    the approximate limit of u at x whenever this limit exists; the
    approximate limit is unique (Federer 2.9.12, p. 158, and 2.8.18). *)
Lemma hsys_approximate_representative (u : X -> Z) :
  exists ut : X -> Z,
    forall x y, hsys_approximate_limit u x y -> ut x = y.
Proof.
have hex (x : X) : exists y : Z,
    (exists y', hsys_approximate_limit u x y') -> hsys_approximate_limit u x y.
  case: (pselect (exists y', hsys_approximate_limit u x y')) => [[y hy]|hn].
    by exists y.
  by exists 0 => h; exfalso; exact: hn h.
have [ut hut] := choice hex.
exists ut => x y hy.
exact: (measure_approximate_limit_unique (euclidean_approximate_context R n)
  (@metric_hausdorff R TZ) (hut x (ex_intro _ y hy)) hy).
Qed.

Variable u : X -> Z.
Hypothesis hu : is_borel_function (u : T -> TZ).

(** Source for [hsys_representative_ae]: Kolasiński (2026), proof of
    3.6, third paragraph: "u(x) = ũ(x) for L^n almost all x ∈ U by
    [Fed69, 2.9.13]"; u is L^n measurable as a Borel map (Federer 2.3.2),
    hence approximately continuous at L^n almost all points (2.9.13,
    p. 159). *)
Lemma hsys_representative_ae (ut : X -> Z) :
  (forall x y, hsys_approximate_limit u x y -> ut x = y) ->
  measure_almost_everywhere Leb [set x | u x = ut x].
Proof.
move=> hut.
have hLm := euclidean_lebesgue_is_measure R n.
have [UZ hUZ] := inner_space_countable_open_base hZ heZ.
have [D [hDc hDd]] := countable_open_base_dense_set (0 : TZ) hUZ.
have hm := borel_map_measure_measurable hLm
  (euclidean_lebesgue_borel_regular R n) hu.
have hc := @measurable_almost_approximately_continuous R MT
  [the metricType R of TZ] (Leb : set MT -> \bar R) CB D
  (partial_function_total (u : T -> TZ)) (euclidean_approximate_context R n)
  hDc hDd hm.
apply: (measure_almost_everywhere_mono hLm _ hc) => x [y [hy hlim]].
by rewrite /= (hut x y hlim).
Qed.

End Representative.

Section TraceContinuity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation MT := [the metricType R of T].
Local Notation CB := (@centered_closed_ball_relation R MT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation J := (@hsys_interval_J R).
Local Notation RL := (real_line_metric R).

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Hypothesis hn2 : (2 <= n)%N.
Hypothesis hW : hsys_weak_solution h H u Du.

(** Source for [hn]: 0 < n, since 2 <= n (3.1). *)
Let hn : (0 < n)%N := ltnW hn2.
(** Source for [i0]: the index of the first coordinate e_1 of R^n, used
    in [GMS98, Chap. 2, Sec. 4.3, Lemma 1] as in the proof of 3.6. *)
Let i0 : 'I_n := Ordinal hn.
Local Notation b := (@coordinate_basis R n i0).

Local Notation aplim_b j x Y := (is_measure_approximate_limit
  (Leb : set MT -> \bar R) CB
  (partial_function_total ((fun z => u z j *: b) : X -> T)) x Y).

(** Source for [hsys_holder_exponent_positive]: the exponent
    1 - (n - 1)/p of [GMS98, Chap. 2, Sec. 4.3, Lemma 1(ii)] is positive
    for p = n. *)
Lemma hsys_holder_exponent_positive : 0 < gms_holder_exponent n (n%:R : R).
Proof.
rewrite /gms_holder_exponent subr_gt0 ltr_pdivrMr ?ltr0n // mul1r ltr_nat.
by case: (n) hn.
Qed.

(** Source for [hsys_coordinate_limit]: Kolasiński (2026), proof of 3.6,
    third paragraph: if, for each i, the map [x ↦ (u(x) • e_i) e_1] has
    an approximate limit y_i e_1 at x, then u has the approximate limit
    Σ_i y_i e_i at x (Federer 2.9.12 and the continuity of the
    coordinate maps). *)
Lemma hsys_coordinate_limit (x : X) (y : 'I_n.+1 -> R) :
  (forall j, aplim_b j x (y j *: b)) ->
  hsys_approximate_limit u x [ffun j => y j].
Proof.
move=> hy.
apply/euclidean_positive_approximate_limit_coordinates => j.
have hc := approximate_limit_continuous_postcompose
  (g := fun Y : T => (Y i0 : RL))
  (@euclidean_coordinate_continuous R n i0 (y j *: b)) (hy j).
have hv : ((y j *: b) i0 : RL) = [ffun j => y j] j.
  by rewrite !ffunE eqxx; exact: mulr1.
rewrite hv in hc.
apply: (approximate_limit_graph_equivalent _ hc) => z v /=.
split.
  move=> [w [<- <-]]; exists (u z); split=> //.
  by rewrite !ffunE eqxx; exact: (esym (mulr1 _)).
move=> [w [<- <-]]; exists (u z j *: b); split=> //.
by rewrite !ffunE eqxx; exact: mulr1.
Qed.

(** Source for [hsys_trace_continuous]: Kolasiński (2026), proof of 3.6,
    third paragraph: by [GMS98, Chap. 2, Sec. 4.3, Lemma 1] with p = n,
    applied to the maps [x ↦ (u(x) • e_i) e_1] for i ∈ {1, …, n+1},
    ũ is continuous on ∂U(0, t) for L^1 almost all t ∈ J; here ũ is any
    map whose value at x is the approximate limit of u at x whenever this
    limit exists. *)
Theorem hsys_trace_continuous (ut : X -> Z) :
  (forall x y, hsys_approximate_limit u x y -> ut x = y) ->
  measure_almost_everywhere_on L1 J
    [set t | {within (hsys_sphere t : set T), continuous (ut : T -> TZ)}].
Proof.
move=> hut.
have hL1m := lebesgue_scalar_is_measure R.
have hp : 1 < (n%:R : R) by rewrite ltr1n.
have hpn : (n.-1)%:R < (n%:R : R) by rewrite ltr_nat; case: (n) hn.
have hgms (j : 'I_n.+1) := @gms_4_3_lemma_1_coordinate_holder R n n.+1 n _ _
  (n%:R) u Du j b 0 1 hn hp hpn hW.2.1 (fun z hz => hz).
have [Zs hZs] := choice hgms.
have hae : measure_almost_everywhere L1 (\bigcap_(j in setT) ~` Zs j).
  apply: (measure_almost_everywhere_countable hL1m (countableP _)) => j _.
  by rewrite /measure_almost_everywhere setCK; exact: (hZs j).1.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono hL1m _ hae) => t hZt /andP[ht0 ht1].
have hgood j := (hZs j).2 t ht0 ht1 (hZt j Logic.I).
(* the approximate limits of the coordinate maps on the sphere *)
have hlim x : hsys_sphere t x -> forall j, aplim_b j x ((ut x j) *: b).
  move=> hx.
  have hxa : NX (x - 0) = t by rewrite subr0.
  have [y hy] := fin_all_exists (fun j => (hgood j).1 x hxa).
  have hy' j : aplim_b j x (y j *: b) := (hy j).2.
  have hux := hut _ _ (hsys_coordinate_limit hy').
  by move=> j; rewrite hux ffunE; exact: hy'.
apply: euclidean_map_continuous => j.
have [_ [K [d [hd hhol]]]] := hgood j.
apply/subspace_continuousP => x hx; apply/cvg_ballP => e he.
pose K' := `|K| + 1.
have hK' : 0 < K' by rewrite ltr_pwDr // normr_ge0.
have hgam := hsys_holder_exponent_positive.
pose d' := Num.min d (real_power (e / (2 * K')) (gms_holder_exponent n
  (n%:R : R))^-1).
have hd' : 0 < d'.
  rewrite lt_min hd real_power_strictly_positive //.
  by rewrite divr_gt0 // mulr_gt0.
change (nbhs (x : T)
  [set y | hsys_sphere t y -> ball (ut x j : R^o) e (ut y j : R^o)]).
apply: (filterS _ (nbhsx_ballx (x : T) d' hd')) => y hy hyS.
have hxy : NX (x - y) < d' by exact: hy.
move: hxy; rewrite lt_min => /andP[hxyd hxyr].
have hx0 : NX (x - 0) = t by rewrite subr0.
have hy0 : NX (y - 0) = t by rewrite subr0.
have hb := hhol x y _ _ hx0 hy0 hxyd (hlim x hx j) (hlim y hyS j).
change (`|ut x j - ut y j| < e).
rewrite -scalerBl inner_normZ coordinate_basis_inner_norm mulr1 in hb.
apply: (le_lt_trans hb).
have hr : real_power (NX (x - y)) (gms_holder_exponent n (n%:R : R)) <=
    e / (2 * K').
  rewrite real_power_le_root ?inner_norm_nonnegative //.
    exact: ltW.
  by rewrite divr_ge0 // ?(ltW he) // mulr_ge0 // ltW.
pose rp := real_power (NX (x - y)) (gms_holder_exponent n (n%:R : R)).
have hKK : K <= K' by apply: (le_trans (ler_norm K)); rewrite lerDl.
apply: (le_lt_trans (ler_wpM2r (real_power_nonnegative _ _) hKK)).
apply: (le_lt_trans (ler_wpM2l (ltW hK') hr)).
have -> : K' * (e / (2 * K')) = e / 2.
  by rewrite invfM mulrC -!mulrA mulVf ?gt_eqF // mulr1.
lra.
Qed.

End TraceContinuity.
