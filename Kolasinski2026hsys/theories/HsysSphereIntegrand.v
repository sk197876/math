(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere): the integrand

      x ↦ |Du(x)|^{n-2} g(v(x)) • Du(x)(|x|^{-1} x)

    of f_g(t) (with v = u) and of β_ρ(g), and the facts about it used in
    the second, fourth and fifth paragraphs of the proof:

    - it is a Borel function when u and Du are Borel maps and g is
      continuous; [x ↦ |x|^{-1} x] is Borel by Federer 3.2.25, p. 261
      ([inner_unit_normalization_borel]), and evaluation
      Hom(R^n, R^{n+1}) × R^n → R^{n+1} is continuous (Federer 2.7.16,
      p. 134, [hom_evaluation_continuous]);
    - "since |Du(x)(|x|^{-1} x)| <= |Du(x)|", its absolute value is at
      most sup |g| |Du(x)|^{n-1};
    - |Du|^{n-1} is summable with respect to a finite measure for which
      |Du|^n is summable: "Since U is bounded, |Du|^{n-1} is L^n ⌞ U
      summable" from |A|^{n-1} <= 1 + |A|^n, and the conclusion drawn
      from H^{n-1}(S) < ∞ in the fourth paragraph by Hölder's inequality
      (Federer 2.4.14, p. 88);
    - |β_ρ(g)| <= sup |g| ∫_S |Du|^{n-1} dH^{n-1}, and β_ρ is linear.

    Also H^{n-1}(∂U(0, ρ)) < ∞ for ρ > 0 (Federer 3.2.13, p. 251, and
    2.10.11; [hausdorff_unit_sphere_mass], [inner_hausdorff_positive_dilation])
    and L^n(U(0, 1)) < ∞ (Federer 2.7.16, p. 135,
    [euclidean_ball_measure]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP InnerProductLaws HilbertFormCompactness InnerMetric HomInner
  HomCompositionDeterminant EuclideanHomInnerCharts InnerNormInequalities
  InnerSpaceCountableBase FiniteNormEquivalence HomSpaceTopology
  CountableOpenBaseUP BorelProductMaps InnerUnitNormalization
  NormBoundedBilinearUP BoundedBilinearContinuity ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasurablePostcomposition MeasureStepIntegralIdentification
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP
  SummableRealArithmetic FiniteMeasureBoundedNorm
  VectorDaniellPairingMeasurability BorelRegularMeasureUP
  BorelRegularRestriction TopologicalBorel BorelFunctionUP BorelFunctionBasic
  BVCurveMeasurable EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions EuclideanBallVolume InnerNormedTopology
  HausdorffMeasure
  HausdorffClosedCoverAgreement InnerHausdorffDilation
  HausdorffUnitSphereMass EuclideanSphereMeasurable.
From Federer Require Import RealPower RealPowerNaturalHausdorff
  PartialNormPower PartialScalarProduct MeasureLpNorm MeasureLpMembershipUP
  MeasureRealLpMembership MeasureHolder TotalScalarLpUP TotalScalarPairing
  SummableRealNormed.
From DPGPR Require Import DgprMainMeasure.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysMapContinuity HsysWeakSolution HsysPushSetting HsysPushBounds
  HsysSphereValues HsysSpherePolar.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereIntegrand.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation BH := (hom_inner_productP hX hZ heX).
Local Notation HXZ := (real_norm_metric_space (inner_norm_real_norm BH)).
Local Notation HT := (inner_metric_space BH).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation HM := (@hausdorff_measure R T (n - 1)).

(** Source for [hsys_sphere_integrand]: Kolasiński (2026), 3.6, the
    integrand |Du(x)|^{n-2} g(v(x)) • Du(x)(|x|^{-1} x) of β_ρ(g), and,
    with v = u, of f_g(t). *)
Definition hsys_sphere_integrand (Du : X -> Hom X Z) (v : X -> Z)
    (g : Z -> Z) (x : X) : R :=
  hsys_hom_norm (Du x) ^+ (n - 2) * dotZ (g (v x)) (Du x ((NX x)^-1 *: x)).

(** Source for [hsys_beta_sphere_integral]: Kolasiński (2026), 3.6: β_ρ(g)
    is the integral of [hsys_sphere_integrand] over ∂U(0, ρ). *)
Lemma hsys_beta_sphere_integral (Du : X -> Hom X Z) (v : X -> Z) (rho : R)
    (g : Z -> Z) :
  hsys_beta_value Du v rho g =
    hsys_sphere_integral (hsys_sphere_integrand Du v g) rho.
Proof. by []. Qed.

(** Source for [hsys_hom_norm_to_inner]: Federer 2.7.16, p. 134: the
    norm topology of Hom(R^n, R^{n+1}) agrees with its inner metric
    topology (1.7.9, p. 35). *)
Lemma hsys_hom_norm_to_inner : continuous (fun A : HXZ => (A : HT)).
Proof. by move=> A W hW; exact: (inner_real_norm_same_nbhs BH A W).2. Qed.

(** Source for [hsys_hom_apply_borel]: Federer 2.2.14, p. 70, and
    2.7.16, p. 134: if F is a Borel map into Hom(R^n, R^{n+1}) and w a
    Borel map into R^n, then [x ↦ F(x)(w(x))] is a Borel map, as the
    composition of the Borel map [x ↦ (F(x), w(x))] (both spaces have
    countable bases, [borel_pair_function]) with the continuous
    evaluation. *)
Lemma hsys_hom_apply_borel (F : T -> Hom X Z) (w : T -> T) :
  is_borel_function (F : T -> HXZ) -> is_borel_function w ->
  is_borel_function (fun x : T => (F x (w x) : TZ)).
Proof.
move=> hF hw.
have hF' : is_borel_function (fun x : T => (F x : HT)).
  exact: borel_function_composition hF
    (continuous_borel_function hsys_hom_norm_to_inner).
have [UH hUH] := inner_space_countable_open_base BH
  (hom_rank_one_baseP heX heZ).
have [UX hUX] := inner_space_countable_open_base hX heX.
have hp := borel_pair_function hUH hUX hF' hw.
exact: borel_function_composition hp
  (continuous_borel_function (hom_evaluation_continuous (hb := heX))).
Qed.

(** Source for [hsys_radial_apply_borel]: Kolasiński (2026), 3.6: if Du
    is a Borel map, so is [x ↦ Du(x)(|x|^{-1} x)], since
    [x ↦ |x|^{-1} x] is Borel (Federer 3.2.25, p. 261). *)
Lemma hsys_radial_apply_borel (Du : X -> Hom X Z) :
  is_borel_function (Du : T -> HXZ) ->
  is_borel_function (fun x : T => (Du x ((NX x)^-1 *: x) : NTZ)).
Proof.
move=> hDu.
have h := hsys_hom_apply_borel hDu (inner_unit_normalization_borel (hB := hX)).
exact: borel_function_composition h
  (continuous_borel_function (@euclidean_distribution_inner_to_norm R n.+1)).
Qed.

Variables (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.
Hypothesis hr : is_borel_regular_measure mu.

(** Source for [hsys_sphere_integrand_measurable]: Kolasiński (2026),
    3.4 and 3.6: if u, Du are Borel maps and g is continuous, the
    integrand of f_g and β_ρ is μ measurable for every Borel regular
    measure μ over R^n (Federer 2.3.2(4)(9), p. 73–74, 2.3.5). *)
Lemma hsys_sphere_integrand_measurable (Du : X -> Hom X Z) (v : X -> Z)
    (g : Z -> Z) :
  is_borel_function (Du : T -> HXZ) -> is_borel_function (v : T -> TZ) ->
  continuous (g : NTZ -> NTZ) ->
  is_measure_measurable_function mu
    (real_total_integrand (hsys_sphere_integrand Du v g)).
Proof.
move=> hDu hv hg.
have hN : is_measure_measurable_function mu (real_total_integrand
    (fun x => hsys_hom_norm (Du x) ^+ (n - 2))).
  apply: (measurable_partial_real_embedding hm).
  apply: (borel_map_measure_measurable hm hr).
  exact: borel_function_composition hDu
    (continuous_borel_function (@hsys_hom_norm_power_continuous R n (n - 2))).
have hgv : is_measure_measurable_function mu
    (partial_function_total (fun x => (g (v x) : NTZ))).
  apply: (borel_map_measure_measurable hm hr).
  apply: (borel_function_composition hv).
  apply: continuous_borel_function => z.
  exact: continuous_comp (@euclidean_distribution_inner_to_norm R n.+1 z)
    (hg z).
have hD : is_measure_measurable_function mu
    (partial_function_total (fun x => (Du x ((NX x)^-1 *: x) : NTZ))).
  exact: (borel_map_measure_measurable hm hr (hsys_radial_apply_borel hDu)).
have hp := hsys_inner_pairing_measurable heZ hm hgv hD.
have hprod := dgpr_real_total_multiply_measurable hm hN hp.
exact: hprod.
Qed.

Hypothesis hn2 : (2 <= n)%N.

(** Source for [hsys_sphere_integrand_bound]: Kolasiński (2026), proof
    of 3.6, fifth paragraph: "Since |Du(x)(|x|^{-1} x)| <= |Du(x)|", the
    integrand is at most sup |g| |Du(x)|^{n-1} in absolute value
    (Cauchy's inequality, Federer 1.7.1, and 1.7.9). *)
Lemma hsys_sphere_integrand_bound (Du : X -> Hom X Z) (v : X -> Z)
    (g : Z -> Z) (c : R) :
  (forall z, NZ (g z) <= c) -> forall x,
  `|hsys_sphere_integrand Du v g x| <= c * hsys_hom_norm (Du x) ^+ n.-1.
Proof.
move=> hc x; rewrite /hsys_sphere_integrand normrM.
have hA := hsys_hom_norm_ge0 (Du x).
rewrite ger0_norm ?exprn_ge0 //.
have -> : n.-1 = (n - 2).+1.
  by move: hn2; case: (n) => [|[|k]] //= _; rewrite subSS subn1.
rewrite exprSr mulrCA; apply: ler_wpM2l; first exact: exprn_ge0.
apply: le_trans (inner_cauchy hZ _ _) _.
have hq : NX ((NX x)^-1 *: x) <= 1.
  rewrite inner_normZ normfV ger0_norm ?inner_norm_nonnegative //.
  by case: (eqVneq (NX x) 0) => [->|h]; rewrite ?invr0 ?mul0r ?mulVf.
apply: ler_pM; [exact: inner_norm_nonnegative|exact: inner_norm_nonnegative|
  exact: hc|].
apply: le_trans (hsys_map_norm_le (Du x) _) _.
by rewrite -[X in _ <= X]mulr1; apply: ler_wpM2l.
Qed.

(** Source for [hsys_power_pred_le]: |A|^{n-1} <= 1 + |A|^n for A ∈
    Hom(R^n, R^{n+1}), the elementary inequality behind the inclusion
    L^n ⊆ L^{n-1} on a space of finite measure. *)
Lemma hsys_power_pred_le (t : R) : 0 <= t -> t ^+ n.-1 <= 1 + t ^+ n.
Proof.
move=> ht; have [h1|h1] := lerP t 1.
  apply: le_trans (ler_wpDr (exprn_ge0 _ ht) (lexx 1)).
  exact: exprn_ile1.
apply: le_trans (ler_wpDl ler01 (lexx _)).
by rewrite -(prednK (ltnW hn2)) exprS ler_peMl ?exprn_ge0 // ltW.
Qed.

(** Source for [hsys_hom_norm_pred_summable]: Kolasiński (2026), proof
    of 3.6, second paragraph ("Since U is bounded, |Du|^{n-1} is L^n ⌞ U
    summable"): if μ is finite and |Du|^n is μ summable, then |Du|^{n-1}
    is μ summable (Federer 2.4.9), by [hsys_power_pred_le] and the
    summability of constants with respect to a finite measure. *)
Lemma hsys_hom_norm_pred_summable (Du : X -> Hom X Z) (m : R) :
  is_borel_function (Du : T -> HXZ) -> mu setT = m%:E ->
  summable_real_functions mu (fun x => hsys_hom_norm (Du x) ^+ n) ->
  exists b : R, is_measure_integral mu
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n.-1)) b%:E.
Proof.
move=> hDu hT [a ha].
have hc := finite_measure_constant_integral hm 1 hT.
rewrite mul1r in hc.
have hc' : is_measure_integral mu (real_total_integrand (fun _ => 1)) m%:E.
  apply: (measure_integral_graph_equivalent _ hc) => x z.
  by rewrite real_total_integrand_graph.
have hG := real_total_integral_add hm hc' ha.
have hF : is_measure_measurable_function mu (real_total_integrand
    (fun x => hsys_hom_norm (Du x) ^+ n.-1)).
  apply: (measurable_partial_real_embedding hm).
  apply: (borel_map_measure_measurable hm hr).
  exact: borel_function_composition hDu
    (continuous_borel_function (@hsys_hom_norm_power_continuous R n n.-1)).
have hle x : `|hsys_hom_norm (Du x) ^+ n.-1| <=
    1 + hsys_hom_norm (Du x) ^+ n.
  rewrite ger0_norm ?exprn_ge0 ?hsys_hom_norm_ge0 //.
  exact: hsys_power_pred_le (hsys_hom_norm_ge0 _).
have [b [hb _]] := real_total_dominated_integral hm hF hG hle.
by exists b.
Qed.

(** Source for [hsys_hom_norm_pred_holder]: Kolasiński (2026), proof of
    3.6, fourth paragraph: "Since H^{n-1}(S) < ∞, Hölder's inequality
    [Fed69, 2.4.14] gives ∫_S |Du|^{n-1} dH^{n-1} < ∞", for a finite
    measure μ for which |Du|^n is μ summable. With p = n/(n-1) and q = n,
    |Du|^{n-1} ∈ L^p(μ), since (|Du|^{n-1})^p = |Du|^n, and 1 ∈ L^q(μ),
    since μ is finite (Federer 2.4.12, p. 86); hence the product
    |Du|^{n-1} of these functions is μ summable by Federer 2.4.14, p. 88
    ([holder_inequality_and_equality]). *)
Lemma hsys_hom_norm_pred_holder (Du : X -> Hom X Z) (m : R) :
  is_borel_function (Du : T -> HXZ) -> mu setT = m%:E ->
  summable_real_functions mu (fun x => hsys_hom_norm (Du x) ^+ n) ->
  exists b : R, is_measure_integral mu
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n.-1)) b%:E.
Proof.
move=> hDu hT [a ha].
pose F x := hsys_hom_norm (Du x) ^+ n.-1.
pose p : R := n%:R / n.-1%:R.
have hn1 : (0 < n.-1)%N by case: (n) hn2 => [|[|k]].
have hp0 : 0 < p by rewrite /p divr_gt0 // ltr0n // (leq_trans hn1) ?leq_pred.
have hp : 1 <= p by rewrite /p ler_pdivlMr ?ltr0n // mul1r ler_nat leq_pred.
have hq : (1 : R) <= n%:R by rewrite ler1n (leq_trans _ hn2).
have hpq : p^-1 + n%:R^-1 = 1.
  rewrite /p invf_div -[X in _ + X]mul1r -mulrDl natr1 prednK.
    by rewrite mulfV // pnatr_eq0 -lt0n (leq_trans _ hn2).
  exact: leq_trans hn2.
have hpow t : 0 <= t -> real_power `|t ^+ n.-1| p = t ^+ n.
  move=> ht; rewrite ger0_norm ?exprn_ge0 // -real_power_natural_exponent //.
  rewrite real_power_positive_iterate ?ltr0n // /p mulrCA mulfV ?mulr1.
    exact: real_power_natural_exponent.
  by rewrite pnatr_eq0 -lt0n.
have hF : is_measure_measurable_function mu (real_total_integrand F).
  apply: (measurable_partial_real_embedding hm).
  apply: (borel_map_measure_measurable hm hr).
  exact: borel_function_composition hDu
    (continuous_borel_function (@hsys_hom_norm_power_continuous R n n.-1)).
have hFs := real_integrand_measurable_scalar_norm hm hF.
have hFp : is_measure_integral mu (partial_norm_power (fun y : R => `|y|) p
    (total_scalar_function F)) a%:E.
  apply: (measure_integral_graph_equivalent _ ha) => x z.
  rewrite real_total_integrand_graph; split.
    by move=> <-; exists (F x); split=> //; rewrite hpow ?hsys_hom_norm_ge0.
  by move=> [y [<- <-]]; rewrite hpow ?hsys_hom_norm_ge0.
have hLpF := measurable_real_finite_norm_lp hm hp hFs
  (@measure_lp_norm_of_integral R T R^o _ (scalar_absolute_value_norm R) mu
    p _ a%:E hm hp hFs hFp).
have hc := finite_measure_constant_integral hm 1 hT.
have hG : is_measure_integral mu
    (real_total_integrand (fun _ : T => 1)) (1 * m)%:E.
  apply: (measure_integral_graph_equivalent _ hc) => x z.
  by rewrite real_total_integrand_graph.
have hGs := real_integrand_measurable_scalar_norm hm hG.1.
have hGp : is_measure_integral mu (partial_norm_power (fun y : R => `|y|)
    n%:R (total_scalar_function (fun _ : T => 1))) (1 * m)%:E.
  apply: (measure_integral_graph_equivalent _ hc) => x z; split.
    by move=> <-; exists 1; split=> //; rewrite normr1 real_power_one_base.
  by move=> [y [<- <-]]; rewrite normr1 real_power_one_base.
have hLpG := measurable_real_finite_norm_lp hm hq hGs
  (@measure_lp_norm_of_integral R T R^o _ (scalar_absolute_value_norm R) mu
    n%:R _ (1 * m)%:E hm hq hGs hGp).
have [b [hb _]] := holder_inequality_and_equality hm hpq hLpF hLpG.
exists b; apply: (measure_integral_graph_equivalent _ hb) => x z.
rewrite (total_scalar_product_integrand_graph F (fun _ => 1)).
by rewrite !real_total_integrand_graph mulr1.
Qed.

(** Source for [hsys_sphere_integrand_summable]: Kolasiński (2026), proof
    of 3.6, second and fifth paragraphs: if |Du|^{n-1} is μ summable
    with integral b, u and Du are Borel maps, g is continuous and
    |g| <= c, then the integrand is μ summable and its integral d
    satisfies |d| <= c b (Federer 2.4.9 and 2.4.4(5)). *)
Lemma hsys_sphere_integrand_summable (Du : X -> Hom X Z) (v : X -> Z)
    (g : Z -> Z) (b c : R) :
  is_borel_function (Du : T -> HXZ) -> is_borel_function (v : T -> TZ) ->
  continuous (g : NTZ -> NTZ) -> (forall z, NZ (g z) <= c) ->
  is_measure_integral mu
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n.-1)) b%:E ->
  exists d : R, is_measure_integral mu
    (real_total_integrand (hsys_sphere_integrand Du v g)) d%:E /\
    `|d| <= c * b.
Proof.
move=> hDu hv hg hc hb.
have hM := hsys_sphere_integrand_measurable hDu hv hg.
have hS := real_total_integral_scale hm c hb.
have hB := @hsys_sphere_integrand_bound Du v g c hc.
exact: (real_total_dominated_integral hm hM hS hB).
Qed.

End SphereIntegrand.

Section SphereFinite.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation HM := (@hausdorff_measure R T (n - 1)).

(** Source for [hsys_sphere_hausdorff_finite]: Federer 3.2.13, p. 251
    ([hausdorff_unit_sphere_mass], H^{n-1}(∂U(0,1)) = n α(n)) and 2.10.11
    (the dilation [x ↦ ρ x] multiplies H^{n-1} by ρ^{n-1}): H^{n-1}(S)
    < ∞ for S = ∂U(0, ρ), ρ > 0, as used in the fourth paragraph of the
    proof of 3.6. *)
Lemma hsys_sphere_hausdorff_finite (rho : R) : (0 < n)%N -> 0 < rho ->
  HM (hsys_sphere rho) =
    (rho ^+ (n - 1) * (n%:R * euclidean_unit_ball_volume R n))%:E.
Proof.
move=> hn hrho.
have -> : hsys_sphere (n := n) rho =
    [set rho *: x | x in hsys_sphere (n := n) 1].
  apply/seteqP; split=> x /=.
    move=> hx; exists (rho^-1 *: x).
      rewrite /hsys_sphere /= inner_normZ normfV ger0_norm ?(ltW hrho) //.
      by rewrite hx mulVf ?gt_eqF.
    by rewrite scalerA mulfV ?gt_eqF ?scale1r.
  move=> [y hy <-]; rewrite /hsys_sphere /= inner_normZ.
  by rewrite ger0_norm ?(ltW hrho) // hy mulr1.
rewrite (inner_hausdorff_positive_dilation (n - 1) _ hrho).
by rewrite /hsys_sphere (hausdorff_unit_sphere_mass R hn).
Qed.

(** Source for [hsys_ball_lebesgue_finite]: Federer 2.7.16, p. 135:
    L^n(U(0, r)) = α(n) r^n for r > 0 ([euclidean_ball_measure]). *)
Lemma hsys_ball_lebesgue_finite (r : R) : 0 < r ->
  Leb (hsys_ball 0 r : set T) = (euclidean_unit_ball_volume R n * r ^+ n)%:E.
Proof.
move=> hr; rewrite -(@euclidean_ball_measure R n 0 r hr).
by congr Leb; apply/seteqP; split=> y /=; rewrite inner_norm_topologyE.
Qed.

End SphereFinite.
