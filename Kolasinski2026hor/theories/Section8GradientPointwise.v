(** MK2, proof of Lemma 8.2(t), p. 38, the pointwise estimate
      ‖Dg(x)‖^2 ≤ ‖ap A f(x)‖^2
        ≤ Q (1 + (Lip f)^2) max {‖T − Tan^m(‖V‖, ξ)‖^2 : ξ ∈ A(x),
                                  Θ^m(‖V‖, ξ) > 0}
    for L^m almost all x ∈ X. It is obtained here from Menne (2012),
    5.7(4)(5) (the parts (7)(a)(b) of Menne (2010), 3.15, on X = X_1),
    Menne (2010), 2.2, and Federer 3.1.2.

    Divergences.
    (a) MK2 cites Menne (2010), 3.15(7)(d), for the second inequality. The
        statement of 3.15 gives (7) only on its own set Y, and 5.7(5)
        gives only (7)(a)(b) on X. The inequality is derived from (7)(a)(b)
        by Menne's proof of (7)(c)(d) (2010, p. 399), which quotes Allard
        8.9(5): the tangent plane S at the point z of A(x) over the sheet i
        contains the graph of the linear part D_i of that sheet
        ([mk2_affine_graph_tangent]), whence
        |D_i(w)| ≤ ‖S − T‖ (|w|^2 + |D_i(w)|^2)^{1/2} and
        ‖D_i‖^2 ≤ (1 + L^2) ‖S − T‖^2 ([mk2_graph_plane_gap]).
    (b) MK2 obtains Dg(x) = Q^{-1} Σ_{i ∈ I(x)} ap Df_i(x) from Menne
        (2010), 2.5(1)(2). Here the linear parts D_i of the approximate
        affine model of 5.7(5)(a) are used directly: η_Q ∘ f has the
        approximate differential Q^{-1} Σ_i D_i on X at x, X has density 1
        at x, and Federer 3.1.2 gives Dg(x) = Q^{-1} Σ_i D_i at every x at
        which g is differentiable and equals η_Q ∘ f on X. Hence
        ‖Dg(x)‖ ≤ max_i ‖D_i‖ without the factor Q^{1/2} of 2.2, and the
        constant 1 + L^2 replaces Q (1 + (Lip f)^2); L is a Lipschitz
        constant of f on X.
    (c) The maximum is replaced by one point z ∈ A(x) at which it is
        attained; there Θ^m(‖V‖, z) is a positive integer, the form used
        with the area formula.

    Representation. As in Menne (2012), Lemma57Statement.v: η_Q is
    [menne_multiple_point_average], the sheets of ap A f(x) are
    [menne_affine_multiple_point], Tan^m(‖V‖, z) is Allard's
    [approximate_tangent_plane], ‖·‖ is the Euclidean operator norm, and
    differentiability of g is Federer's [has_norm_differential]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities Hom HomInner HomSpaceTopology AdjointUP Bilinear
  OrthogonalMaps MetricClosedBalls MetricDensities PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureAlmostUP NonnegativeSum EuclideanLebesgueDimensions TangentConeUP
  EuclideanHomOperator NormDifferentialUP ApproximateDifferentialUP
  ApproximateDifferentialUniqueness OrdinaryDifferentialOnDensityDomain Rademacher
  MeasureApproximateLimitUP CenteredBallRelations EuclideanDensityGoodPoint
  LocalZeroDensity EuclideanApproximateContext RealMetricBackground MeasureSetDensity
  HilbertFormCompactness.
From Menne2010 Require Import MultiplePoints MatchingMetric MultiplePointMass AffineMultiplePoints
  AffineSheetNorm AffineMetricSlope AffineOperatorComparison ApproximateAffineSlope
  ApproximateAffineUniqueness.
From Federer Require Import MeasureAlmostBasic LipschitzUP WeightedCountingMeasure
  NonnegativeSumSupport NonnegativeSumProduct.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds
  AllardRectifiableVarifolds AllardProjectionGapDecomposition AllardHomInnerProduct.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import MultiplePointAverage Lemma57Statement.
From MK2 Require Import Section8LemmaSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [mk2_differential_on_density_domain]: Federer 3.1.2,
    p. 212, and 3.1.7, p. 217: a map differentiable at x has the same
    approximate differential on every set of density one at x containing x.
    Supporting lemma. *)
Lemma mk2_differential_on_density_domain (R : realType) (m k : nat) (D : set (R_n R m))
    (g : R_n R m -> R_n R k) (x : R_n R m) (L : Hom (R_n R m) (R_n R k)) :
  (0 < m)%N -> D x ->
  partial_function_graph (measure_set_density (@euclidean_lebesgue_measure R m)
    (@centered_closed_ball_relation R (inner_metric_space (@euclidean_inner_productP R m)))
    (~` D)) x 0 ->
  has_norm_differential (inner_norm (@euclidean_inner_productP R m))
    (inner_norm (@euclidean_inner_productP R k)) setT g x L ->
  has_approximate_differential (inner_norm (@euclidean_inner_productP R k)) D g x L.
Proof.
case: m D g x L=> [//|m] D g x L _ Dx density differential.
exact: (ordinary_differential_on_density_domain (inner_norm_real_norm _) (fun _ _ => erefl)
  Dx density differential).
Qed.

Section AffineAverage.
Variables (R : realType) (m k Q : nat).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation QQ := (menne_multiple_point_space Xk Q).
Local Notation G := (@menne_matching_distance R Xk Q).
Local Notation eta := (@menne_multiple_point_average R k Q).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation centred := (@centered_closed_ball_relation R Xm).
Variables (values : 'I_Q -> Ek) (linear : 'I_Q -> Hom Em Ek).
Local Notation A := (menne_affine_multiple_point values linear).

(** Source for [mk2_affine_average]: Menne (2012), 2.1, p. 11, and Menne
    (2010), 2.2, p. 374: η_Q of the affine function
    Σ_i [[values_i + D_i(v)]] is η_Q(A(0)) + Q^{-1} Σ_i D_i(v). Supporting
    lemma. *)
Lemma mk2_affine_average (v : Em) :
  eta (A v) = eta (A 0) + ((Q%:R)^-1 *: \sum_i linear i) v.
Proof.
rewrite /menne_affine_multiple_point !menne_multiple_point_averageE hom_scaleE.
rewrite -scalerDr; congr (_ *: _).
have sum_eval (F : 'I_Q -> Hom Em Ek) : (\sum_i F i) v = \sum_i F i v.
  elim/big_ind2: _ => [|a x b y hx hy|i _]; [exact: hom_zeroE| |by []].
  by rewrite hom_addE hx hy.
rewrite sum_eval -big_split /=; apply: eq_bigr=> i _.
by rewrite !tnth_map /= tnth_ord_tuple -[linear i 0]hom_as_linearE linear0 addr0.
Qed.

(** Source for [mk2_affine_lipschitz]: Menne (2010), 2.2, p. 374:
    Lip A ≤ |A|, with |A| = (Σ_i |D_i|^2)^{1/2}. Supporting lemma. *)
Lemma mk2_affine_lipschitz (a b : Em) :
  G (A a) (A b) <= menne_affine_seminorm linear * Nm (a - b).
Proof.
have seminorm0 : 0 <= menne_affine_seminorm linear := sqrtr_ge0 _.
have /andP [_ upper] := menne_affine_metric_slope_hilbert_upper values linear 0.
exact: (menne_affine_metric_slope_bound values linear 0 seminorm0).1 upper a b.
Qed.

(** Source for [mk2_affine_model_base_value]: Menne (2010), 2.2,
    p. 374: if f is Lipschitzian on D and approximately affinely approximable
    at x ∈ D with approximation A, then f(x) = A(0), since D has density one at
    x and f and A are continuous. Supporting lemma. *)
Lemma mk2_affine_model_base_value (D : set Xm) (f : Em -> QQ) (x : Em) (L : R) :
  0 <= L -> (forall y z, D y -> D z -> G (f y) (f z) <= L * Nm (y - z)) ->
  menne_approximate_affine_model D f x A -> f x = A 0.
Proof.
move=> L0 lipschitz model.
pose c := menne_affine_seminorm linear.
have c0 : 0 <= c := sqrtr_ge0 _.
have good := menne_affine_model_good_density model ltr01.
have [d [d0 points]] := euclidean_zero_density_good_point good good ltr01.
apply: menne_matching_distance_separates; apply/eqP; rewrite eq_le.
rewrite (menne_tuple_distance_ge0 _ _) andbT.
apply/ler_addgt0Pr=> e e0; rewrite add0r.
pose K := L + 1 + c.
have K0 : 0 < K by rewrite /K -addrA ltr_wpDl // ltr_pwDl.
pose delta := Num.min (d / 2) (e / K).
have delta0 : 0 < delta by rewrite lt_min divr_gt0 // divr_gt0.
have delta_d : delta < d.
  have half : delta <= d / 2 by rewrite /delta ge_min lexx.
  by apply: le_lt_trans half _; rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
have ball_sub : metric_closed_ball (x : Xm) (1 * delta) `<=` metric_closed_ball (x : Xm) delta.
  by rewrite mul1r.
have [v [ball_v good_v]] := points delta x delta0 delta_d ball_sub.
move: good_v=> [/contrapT [Dv [vx close_v]] _].
have Nv : Nm (v - x) <= delta.
  move: ball_v; rewrite mul1r /metric_closed_ball /= inner_metric_distanceE.
  by rewrite -inner_normN opprB.
have Dx : D x := model.1.
apply: le_trans (menne_matching_distance_triangle _ (f v) _) _.
apply: le_trans (lerD (lipschitz _ _ Dx Dv) (menne_matching_distance_triangle _ (A (v - x)) _))
  _.
have step : G (A (v - x)) (A 0) <= c * Nm (v - x).
  by have := mk2_affine_lipschitz (v - x) 0; rewrite subr0.
have Nxv : Nm (x - v) = Nm (v - x) by rewrite -inner_normN opprB.
rewrite Nxv; rewrite mul1r in close_v.
have : L * Nm (v - x) + (G (f v) (A (v - x)) + G (A (v - x)) (A 0)) <= K * Nm (v - x).
  by rewrite /K !mulrDl mul1r -addrA lerD2l lerD // ltW.
move=> bound; apply: le_trans bound _.
apply: le_trans (_ : K * delta <= e).
  by rewrite ler_pM2l.
have third : delta <= e / K by rewrite /delta ge_min lexx orbT.
by rewrite -ler_pdivlMl // mulrC.
Qed.

(** Source for [mk2_affine_model_domain_density]: Federer 2.9.12,
    pp. 158–159: the domain D of an approximately affinely approximable map
    has density one at the point of approximation. Supporting lemma. *)
Lemma mk2_affine_model_domain_density (D : set Xm) (f : Em -> QQ) (x : Em) :
  menne_approximate_affine_model D f x A ->
  partial_function_graph (measure_set_density Leb centred (~` D)) x 0.
Proof.
move=> [_ limit].
have missing := approximate_limit_domain_density limit.
apply: (local_zero_density_mono (euclidean_approximate_context R m) openT (I : setT x) _
  missing)=> z _ notD [y [[Dz _] _]].
exact: notD Dz.
Qed.

(** Source for [mk2_affine_model_average_differential]: Menne (2012),
    2.1, p. 11, and Federer 3.1.2, p. 212: if f is approximately affinely
    approximable on D at x with approximation A, A(0) = f(x) and g = η_Q ∘ f
    on D, then g has the approximate differential Q^{-1} Σ_i D_i on D at x,
    since |η_Q(S) − η_Q(S')| ≤ Q^{-1/2} G(S, S'). Supporting lemma. *)
Lemma mk2_affine_model_average_differential (D : set Xm) (f : Em -> QQ) (g : Em -> Ek)
    (x : Em) :
  (0 < Q)%N -> menne_approximate_affine_model D f x A -> f x = A 0 ->
  (forall y, D y -> g y = eta (f y)) ->
  has_approximate_differential Nk D g x ((Q%:R)^-1 *: \sum_i linear i).
Proof.
move=> Q0 [Dx limit] base g_eta.
split=> // W W0.
have [e e0 ball_W] := (metricType_numDomainType.nbhs_mdistP (0 : real_line_metric R) W).1 W0.
pose sQ := Num.sqrt (Q%:R : R).
have sQ0 : 0 < sQ by rewrite sqrtr_gt0 ltr0n.
pose W' := [set t : real_line_metric R | mdist (0 : real_line_metric R) t < e * sQ].
have W'0 : nbhs (0 : real_line_metric R) W'.
  have eQ0 : 0 < e * sQ by rewrite mulr_gt0.
  by apply/(metricType_numDomainType.nbhs_mdistP (0 : real_line_metric R) W');
    exists (e * sQ).
have zero := limit W' W'0.
apply: (local_zero_density_mono (euclidean_approximate_context R m) openT (I : setT x) _
  zero)=> z _ bad_z menne_z; apply: bad_z.
move: menne_z=> [t [[[Dz zx] graph_t] W't]].
exists (Nk (g z - g x - ((Q%:R)^-1 *: \sum_i linear i) (z - x)) / Nm (z - x)).
split; first exact: (conj (conj Dz zx) erefl).
apply: ball_W; rewrite /= real_line_metric_distanceE sub0r normrN.
have t_eq : t = G (f z) (A (z - x)) / Nm (z - x) by rewrite -graph_t.
move: W't; rewrite /W' /= real_line_metric_distanceE sub0r normrN t_eq.
have Nzx : 0 < Nm (z - x).
  by rewrite lt_def inner_norm_nonnegative andbT inner_norm_eq0 ?subr_eq0.
have q0 : 0 <= Nk (g z - g x - ((Q%:R)^-1 *: \sum_i linear i) (z - x)) / Nm (z - x).
  by rewrite divr_ge0 // inner_norm_nonnegative.
have G0 : 0 <= G (f z) (A (z - x)) / Nm (z - x).
  by rewrite divr_ge0 ?menne_tuple_distance_ge0 // ltW.
rewrite ger0_norm // ger0_norm //.
have remainder : g z - g x - ((Q%:R)^-1 *: \sum_i linear i) (z - x) =
    eta (f z) - eta (A (z - x)).
  by rewrite g_eta // g_eta // base (mk2_affine_average (z - x)) opprD addrA.
rewrite remainder=> lt_G.
have lip := menne_multiple_point_average_lipschitz Q0 (f z) (A (z - x)).
rewrite -(ltr_pM2r sQ0); apply: le_lt_trans _ (_ : G (f z) (A (z - x)) / Nm (z - x) < e * sQ)
  => //.
have key : Nk (eta (f z) - eta (A (z - x))) * sQ <= G (f z) (A (z - x)).
  by rewrite -ler_pdivlMr // [_ / sQ]mulrC.
rewrite mulrAC; apply: ler_wpM2r key.
by rewrite invr_ge0 ltW.
Qed.

(** Source for [mk2_affine_model_gradient]: MK2, proof of Lemma 8.2(t),
    p. 38: "For L^m almost all x ∈ X, Dg(x) = Q^{-1} Σ ap Df_i(x)". If f is
    Lipschitzian on D with an approximate affine model A at x, g = η_Q ∘ f on D
    and g is differentiable at x, then Dg(x) = Q^{-1} Σ_i D_i; Federer
    3.1.2, uniqueness of approximate differentials. Proof step. *)
Lemma mk2_affine_model_gradient (D : set Xm) (f : Em -> QQ) (g : Em -> Ek) (x : Em) (L : R)
    (Dgx : Hom Em Ek) :
  (0 < m)%N -> (0 < Q)%N -> 0 <= L ->
  (forall y z, D y -> D z -> G (f y) (f z) <= L * Nm (y - z)) ->
  menne_approximate_affine_model D f x A -> (forall y, D y -> g y = eta (f y)) ->
  has_norm_differential Nm Nk setT g x Dgx -> Dgx = (Q%:R)^-1 *: \sum_i linear i.
Proof.
move=> m0 Q0 L0 lipschitz model g_eta differential.
have base := mk2_affine_model_base_value L0 lipschitz model.
have average := mk2_affine_model_average_differential Q0 model base g_eta.
have ordinary := mk2_differential_on_density_domain m0 model.1
  (mk2_affine_model_domain_density model) differential.
exact: (approximate_differential_unique (inner_norm_real_norm _) ordinary average).
Qed.

(** Source for [mk2_affine_average_operator_norm]: Menne (2010), 2.2,
    p. 374: ‖Q^{-1} Σ_i D_i‖ ≤ max {‖D_i‖ : i = 1, …, Q}. Supporting
    lemma. *)
Lemma mk2_affine_average_operator_norm : (0 < Q)%N ->
  euclidean_operator_norm ((Q%:R)^-1 *: \sum_i linear i) <=
    menne_affine_max_operator_norm linear.
Proof.
move=> Q0.
pose M := menne_affine_max_operator_norm linear.
have M0 : 0 <= M := bigmax_ge_id _ _ _ _.
apply: hom_operator_norm_least; first exact: M0.
move=> w.
have sum_eval (F : 'I_Q -> Hom Em Ek) : (\sum_i F i) w = \sum_i F i w.
  elim/big_ind2: _ => [|a y b z hy hz|i _]; [exact: hom_zeroE| |by []].
  by rewrite hom_addE hy hz.
rewrite hom_scaleE sum_eval inner_normZ ger0_norm ?invr_ge0 ?ler0n //.
have triangle : Nk (\sum_i linear i w) <= \sum_i Nk (linear i w).
  elim/big_ind2: _ => [|a y b z hy hz|i _].
  - by rewrite inner_norm0.
  - exact: le_trans (inner_norm_triangle _ y z) (lerD hy hz).
  - exact: lexx.
have each : \sum_i Nk (linear i w) <= \sum_(i < Q) M * Nm w.
  apply: ler_sum=> i _.
  apply: le_trans (hom_operator_norm_bound (@euclidean_inner_productP R m)
    (@euclidean_inner_productP R k) (@coordinate_basisP R m) (linear i) w) _.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  exact: le_bigmax.
rewrite sumr_const card_ord in each.
rewrite ler_pdivrMl ?ltr0n //; apply: le_trans triangle _; apply: le_trans each _.
by rewrite mulr_natl; exact: lexx.
Qed.

(** Source for [mk2_affine_graph_tangent]: Federer 3.1.21, p. 233, and
    Menne (2010), 3.15(7)(b), p. 391: the graph of the linear part D_i of
    the sheet i lies in the tangent cone of graph_Q A(· − x) at
    (x, values_i). Supporting lemma. *)
Lemma mk2_affine_graph_tangent (x : Em) (i : 'I_Q) (w : Em) :
  norm_tangent_cone (@menne_join_norm R m k)
    (menne_qvalued_graph setT (fun v => A (v - x))) (x, values i) (w, linear i w).
Proof.
move=> e e0.
pose J := @menne_join_norm R m k (w, linear i w).
have J0 : 0 <= J := sqrtr_ge0 _.
have [t t0 tJ] : exists2 t : R, 0 < t & t * J < e.
  have u0 : 0 < 1 + J by rewrite ltr_pwDl.
  have a0 : 0 < e / (1 + J) by rewrite divr_gt0.
  exists (e / (1 + J)) => //.
  have identity : e / (1 + J) * J = e - e / (1 + J).
    by field; rewrite gt_eqF.
  rewrite identity; move: a0; set a := e / (1 + J); lra.
exists (x + t *: w, values i + t *: linear i w), t^-1.
have scale : (x + t *: w, values i + t *: linear i w) - (x, values i) = t *: (w, linear i w).
  change ((x + t *: w - x, values i + t *: linear i w - values i) =
    (t *: w, t *: linear i w)).
  by rewrite !(addrC _ (t *: _)) !addrK.
have join_scale : @menne_join_norm R m k (t *: (w, linear i w)) = t * J.
  rewrite /menne_join_norm /J /= !inner_normZ ger0_norm ?ltW // !exprMn -mulrDr.
  by rewrite sqrtrM ?sqr_ge0 // sqrtr_sqr ger0_norm ?ltW.
split.
  split=> //; rewrite /= addrAC subrr add0r menne_qpoint_supportE; apply/tnthP.
  exists i; rewrite tnth_map tnth_ord_tuple -[linear i (t *: w)]hom_as_linearE.
  by rewrite linearZ.
split; first by rewrite invr_gt0.
rewrite scale join_scale scalerA mulVf ?gt_eqF // scale1r subrr; split=> //.
by rewrite /menne_join_norm /= !inner_norm0 expr0n /= addr0 sqrtr0.
Qed.

End AffineAverage.

Section PointwiseBound.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation hP := (@euclidean_inner_productP R (m + k)).
Local Notation hPm := (@euclidean_inner_productP R m).
Local Notation hPk := (@euclidean_inner_productP R k).
Local Notation X := (inner_metric_space hP).
Local Notation Xm := (inner_metric_space hPm).
Local Notation Xk := (inner_metric_space hPk).
Local Notation N := (inner_norm hP).
Local Notation Nm := (inner_norm hPm).
Local Notation Nk := (inner_norm hPk).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation ON := (@euclidean_operator_norm R (m + k) (m + k)).
Local Notation OW := (@euclidean_operator_norm R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

(** Source for [mk2_8_2_pythagoras]: MK2, Lemma 8.2(ii): with
    T = p^* ∘ p and T^⊥ = q^* ∘ q one has |z|^2 = |p(z)|^2 + |q(z)|^2 and
    |z − T(z)| = |q(z)| for z ∈ R^n. Supporting lemma. *)
Lemma mk2_8_2_pythagoras (T : G) (p : Hom E Em) (q : Hom E Ek) (z : E) :
  mk2_8_2_projections T p q ->
  N z ^+ 2 = Nm (p z) ^+ 2 + Nk (q z) ^+ 2 /\ N (z - (set_val T : Hom E E) z) = Nk (q z).
Proof.
move=> projections.
have hT := projection_grassmannP T.
have [normT normperp] := mk2_8_2_projections_norms projections z.
have pythagoras := allard_projector_pythagoras (orthogonal_projector_idempotent hT)
  (orthogonal_projector_symmetric hT) z.
rewrite (linB (hom_eval_linear z)) hom_of_linearE normT normperp in pythagoras.
by split=> //; rewrite pythagoras.
Qed.

(** Source for [mk2_graph_plane_gap]: Menne (2010), proof of 3.15(7)(c)(d),
    p. 399, with Allard 8.9(5) and Kolasiński (2017), Remark 4.2: if the
    m-plane S contains the graph {w + q^*(D(w)) : w ∈ T} of a linear map D
    with ‖D‖ ≤ L, then ‖D‖^2 ≤ (1 + L^2) ‖S − T‖^2; indeed
    |D(w)| = |(S − T)(v)| ≤ ‖S − T‖ (|w|^2 + |D(w)|^2)^{1/2} for the point v
    of S with p(v) = w and q(v) = D(w). Supporting lemma. *)
Lemma mk2_graph_plane_gap (T S : G) (p : Hom E Em) (q : Hom E Ek) (D : Hom Em Ek) (L : R) :
  mk2_8_2_projections T p q -> 0 <= L -> OW D <= L ->
  (forall w, exists2 v, range (set_val S : Hom E E) v & p v = w /\ q v = D w) ->
  OW D ^+ 2 <= (1 + L ^+ 2) * ON ((set_val S : Hom E E) - set_val T) ^+ 2.
Proof.
move=> projections L0 DL graph.
pose c := ON ((set_val S : Hom E E) - set_val T).
have c0 : 0 <= c := hom_operator_norm_nonnegative _ _ _ _.
have hS := projection_grassmannP S.
pose s := Num.sqrt (1 + L ^+ 2).
have s0 : 0 <= s := sqrtr_ge0 _.
have bound w : Nk (D w) <= s * c * Nm w.
  have [_ [u _ <-] [pv qv]] := graph w.
  pose v := (set_val S : Hom E E) u.
  have Sv : (set_val S : Hom E E) v = v := orthogonal_projector_idempotent hS u.
  have [pythagoras perp] := mk2_8_2_pythagoras v projections.
  rewrite -/v pv qv in pythagoras perp.
  have gap : Nk (D w) <= c * N v.
    have := hom_operator_norm_bound hP hP (@coordinate_basisP R (m + k))
      ((set_val S : Hom E E) - set_val T) v.
    by rewrite (linB (hom_eval_linear v)) /= Sv perp.
  have Dw : Nk (D w) <= L * Nm w.
    apply: le_trans (hom_operator_norm_bound hPm hPk (@coordinate_basisP R m) D w) _.
    by apply: ler_wpM2r; [exact: inner_norm_nonnegative | exact: DL].
  have a0 := inner_norm_nonnegative hPk (D w).
  have b0 := inner_norm_nonnegative hPm w.
  have v0 := inner_norm_nonnegative hP v.
  have square : Nk (D w) ^+ 2 <= (s * c * Nm w) ^+ 2.
    rewrite !exprMn sqr_sqrtr ?addr_ge0 ?sqr_ge0 //.
    move: pythagoras gap Dw a0 b0 v0 c0 L0.
    set a := Nk (D w); set b := Nm w; set n := N v.
    move=> pythagoras gap Dw a0 b0 v0 c0 L0.
    have a2 : a ^+ 2 <= c ^+ 2 * n ^+ 2.
      by rewrite -exprMn; apply: lerXn2r; rewrite ?nnegrE ?mulr_ge0.
    have aL : a ^+ 2 <= L ^+ 2 * b ^+ 2.
      by rewrite -exprMn; apply: lerXn2r; rewrite ?nnegrE ?mulr_ge0.
    nra.
  have rhs0 : 0 <= s * c * Nm w by rewrite !mulr_ge0 // inner_norm_nonnegative.
  by rewrite -(@ler_pXn2r R 2%N isT _ _ (inner_norm_nonnegative _ _) rhs0).
have DS : OW D <= s * c.
  apply: hom_operator_norm_least; first exact: mulr_ge0.
  exact: bound.
have := lerXn2r 2 (hom_operator_norm_nonnegative _ _ _ _) (mulr_ge0 s0 c0) DS.
by rewrite exprMn sqr_sqrtr ?addr_ge0 ?sqr_ge0.
Qed.

(** Source for [mk2_fibre_sheet_point]: MK2, Lemma 8.2(ix)(x), p. 34: if
    x ∈ X, f(x) = Σ_j [[values_j]], Σ_{z ∈ A(x)} Θ^m(‖V‖, z) = Q and
    Θ^m(‖V‖, z) = Θ^0(‖f(x)‖, q(z)) for z ∈ A(x), then every values_i equals
    q(z) for some z ∈ A(x); otherwise the sum would be at most Q − 1, since
    q is injective on A(x). Supporting lemma. *)
Lemma mk2_fibre_sheet_point (Q : nat) (mu : set X -> \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (A : set X) (x : Em)
    (f : Em -> menne_multiple_point_space Xk Q) (values : 'I_Q -> Ek)
    (linear : 'I_Q -> Hom Em Ek) (i : 'I_Q) :
  mk2_8_2_projections T p q -> f x = menne_affine_multiple_point values linear 0 ->
  nonnegative_sum (menne2012_fibre p A x) (upper_metric_density m mu) = (Q%:R)%:E ->
  (forall z, menne2012_fibre p A x z -> partial_function_graph (metric_density m mu) z
    ((menne_multiplicity (f x) (q z : Xk))%:R)%:E) ->
  exists2 z, menne2012_fibre p A x z & q z = values i.
Proof.
move=> projections base sum density.
apply: contrapT=> none.
pose F := menne2012_fibre p A x.
have injective z1 z2 : F z1 -> F z2 -> q z1 = q z2 -> z1 = z2.
  move=> [_ p1] [_ p2] q12.
  have [pythagoras _] := mk2_8_2_pythagoras (z1 - z2) projections.
  rewrite (linB (hom_linear p)) (linB (hom_linear q)) p1 p2 q12 !subrr !inner_norm0
    expr0n /= addr0 in pythagoras.
  apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hP).
  by move: pythagoras=> /eqP; rewrite sqrf_eq0.
pose mult y := ((menne_multiplicity (f x) y)%:R : R)%:E.
have sum_mult : nonnegative_sum F (upper_metric_density m mu) =
    nonnegative_sum F (fun z => mult (q z)).
  by apply: nonnegative_sum_ext=> z Fz; have [-> _] := density z Fz.
have image : nonnegative_sum F (fun z => mult (q z)) =
    nonnegative_sum ((fun z => q z : Xk) @` F) mult.
  by rewrite (nonnegative_sum_injective_image injective) // => z _; rewrite lee_fin ler0n.
rewrite sum_mult image -weighted_counting_measure_sum in sum.
change (menne_multiple_point_mass R (f x) ((fun z => q z : Xk) @` F) = (Q%:R)%:E) in sum.
rewrite base menne_multiple_point_massE in sum.
pose c (j : 'I_Q) : R := if `[< ((fun z => q z : Xk) @` F) (values j) >] then 1 else 0.
have count : \sum_j c j <= (Q%:R - 1).
  rewrite (bigD1 i) //= {1}/c asboolF; last first.
    by move=> [z Fz qz]; apply: none; exists z.
  have rest : \sum_(j < Q | j != i) c j <= \sum_(j < Q | j != i) (1 : R).
    by apply: ler_sum=> j _; rewrite /c; case: asboolP.
  rewrite add0r; apply: le_trans rest _.
  rewrite sumr_const cardC1 card_ord.
  have Q0 : (0 < Q)%N := leq_ltn_trans (leq0n i) (ltn_ord i).
  by rewrite -subn1 natrB.
have total : \sum_j (if `[< ((fun z => q z : Xk) @` F)
    (tnth [tuple (values j + linear j 0 : Xk) | j < Q] j) >] then 1%E else 0%E) =
    (\sum_j c j)%:E.
  rewrite -sumEFin; apply: eq_bigr=> j _.
  rewrite tnth_map tnth_ord_tuple -[linear j 0]hom_as_linearE linear0 addr0 /c.
  by case: asboolP.
rewrite total in sum.
have : ((Q%:R : R) <= Q%:R - 1) by rewrite -lee_fin -sum lee_fin.
lra.
Qed.

(** Source for [mk2_sheet_tangent_gap]: Menne (2010), proof of
    3.15(7)(c)(d), p. 399: if z lies over x in the sheet i, so that
    q(z) = values_i, and the image of Tan^m(‖V‖, z) = S under (p, q) is the
    tangent cone of graph_Q ap A f(x) at (x, q(z)) (5.7(5)(b)), then
    ‖D_i‖^2 ≤ (1 + L^2) ‖S − T‖^2 whenever ‖D_i‖ ≤ L. Supporting lemma. *)
Lemma mk2_sheet_tangent_gap (Q : nat) (T S : G) (p : Hom E Em) (q : Hom E Ek)
    (values : 'I_Q -> Ek) (linear : 'I_Q -> Hom Em Ek) (x : Em) (i : 'I_Q) (z : X) (L : R) :
  mk2_8_2_projections T p q -> 0 <= L -> OW (linear i) <= L -> q z = values i ->
  [set (p v, q v) | v in range (set_val S : Hom E E)] =
    norm_tangent_cone (@menne_join_norm R m k)
      (menne_qvalued_graph setT
        (fun v => menne_affine_multiple_point values linear (v - x))) (x, q z) ->
  OW (linear i) ^+ 2 <= (1 + L ^+ 2) * ON ((set_val S : Hom E E) - set_val T) ^+ 2.
Proof.
move=> projections L0 DL qz image.
apply: mk2_graph_plane_gap projections L0 DL _ => w.
have := mk2_affine_graph_tangent values linear x i w.
rewrite -qz -image=> -[v Sv [pv qv]].
by exists v.
Qed.

(** Source for [mk2_8_2_gradient_pointwise]: MK2, proof of Lemma 8.2(t),
    p. 38: "For L^m almost all x ∈ X, Dg(x) = (1/Q) Σ_{i ∈ I(x)} ap Df_i(x).
    Employing [Menne 2010, 2.2, 2.5(2), 3.15(7)(d)] and [Allard 3.5(1)(b)]
    we conclude that for L^m almost all x ∈ X ... ‖Dg(x)‖^2 ≤
    ‖ap A f(x)‖^2 ≤ Q(1 + (Lip f)^2) max {‖T − Tan^m(‖V‖, ξ)‖^2 : ξ ∈ A(x),
    Θ^m(‖V‖, ξ) > 0}." Here the conclusion holds at every x of X with
    the property 5.7(5) (L^m almost all x ∈ X) at which g is differentiable,
    with the sharper factor 1 + L^2 in place of Q(1 + L^2), L a Lipschitz
    constant of f on X; the maximum is attained at a point z of A(x) at
    which Θ^m(‖V‖, z) is a positive integer. The inference uses Menne's proof of 3.15(7)(c)(d)
    (header, divergence (a)). Direct formalisation (with divergences). *)
Theorem mk2_8_2_gradient_pointwise (Q : nat) (mu : set X -> \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (A : set X) (f : Em -> menne_multiple_point_space Xk Q) (g : Em -> Ek)
    (L : R) :
  (0 < m)%N -> (0 < Q)%N -> 0 <= L -> mk2_8_2_projections T p q ->
  mk2_8_2_f_requirement mu p q A f ->
  menne2012_lipschitz_bound (mk2_8_2_X mu p A Q) f L ->
  menne2012_tangent_property mu p q (mk2_8_2_X mu p A Q) f ->
  (forall y, mk2_8_2_X mu p A Q y -> g y = menne_multiple_point_average (f y)) ->
  measure_almost_everywhere_on Leb (mk2_8_2_X mu p A Q) [set x | forall Dgx : Hom Em Ek,
    has_norm_differential Nm Nk setT g x Dgx ->
    exists z S, [/\ menne2012_fibre p A x z,
      exists2 j : nat, (0 < j)%N & partial_function_graph (metric_density m mu) z (j%:R)%:E,
      partial_function_graph (@approximate_tangent_plane R (m + k) m mu) z S &
      OW Dgx ^+ 2 <= (1 + L ^+ 2) * ON ((set_val S : Hom E E) - set_val T) ^+ 2]].
Proof.
move=> m0 Q0 L0 projections requirement lipschitz tangent average.
apply/(measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R m) _
  ((measure_almost_everywhere_on_implication _ _ _).1 tangent)).
move=> x tangent_x X0x Dgx differential.
have [values [linear [[model _] sheets]]] := tangent_x X0x.
have lip y z : mk2_8_2_X mu p A Q y -> mk2_8_2_X mu p A Q z ->
    menne_matching_distance (f y) (f z) <= L * Nm (y - z).
  by move=> hy hz; rewrite -inner_metric_distanceE; exact: lipschitz.
have base := mk2_affine_model_base_value L0 lip model.
have Dg_eq := mk2_affine_model_gradient m0 Q0 L0 lip model average differential.
have [i _ max_i] := @eq_bigmax _ _ _ 0 (Ordinal Q0) xpredT (fun i => OW (linear i)) isT
  (fun i _ => hom_operator_norm_nonnegative _ _ _ _).
have max_L : menne_affine_max_operator_norm linear <= L.
  have [below _] := andP (menne_affine_slope_operator_comparison values linear 0).
  rewrite -lee_fin; apply: le_trans below _.
  exact: menne_approximate_affine_slope_le_lipschitz L0 lip model 0.
have DL : OW (linear i) <= L by rewrite -max_i.
have [z fibre_z qz] := mk2_fibre_sheet_point i projections base X0x.2.1
  (fun z fz => requirement x z X0x fz).
have support : menne_qpoint_support (f x) (q z).
  rewrite base qz menne_qpoint_supportE; apply/tnthP.
  by exists i; rewrite tnth_map tnth_ord_tuple -[linear i 0]hom_as_linearE linear0 addr0.
have [S [tangent_S image]] := sheets z fibre_z.2 support.
exists z, S; split=> //.
  by exists (menne_multiplicity (f x) (q z)); last exact: requirement x z X0x fibre_z.
apply: le_trans (mk2_sheet_tangent_gap projections L0 DL qz image).
apply: lerXn2r; rewrite ?nnegrE ?hom_operator_norm_nonnegative //.
have := mk2_affine_average_operator_norm linear Q0.
by rewrite -Dg_eq /menne_affine_max_operator_norm max_i.
Qed.

End PointwiseBound.
