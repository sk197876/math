(** Gilbarg and Trudinger (2001), Lemma 7.5, p. 151, and its proof,
    pp. 151–152, applied to maps into R^k. For f of class 1 on R^k with
    bounded partial derivatives and u : Omega -> R^k whose coordinates
    have weak derivatives D_i u_j = W_j, the composite f(u) has the weak
    derivative D_i(f(u)) = Df(u)(W). As in the printed proof, the
    regularisations u_m of u are smooth, f(u_m) -> f(u) and
    Df(u_m)(D_i u_m) -> Df(u)(W) in L1 on the support of a test, the
    latter along a subsequence converging almost everywhere and by
    dominated convergence, and (7.16) passes to the limit. The case
    k = 1 is Lemma 7.5; the case of general k is asserted in Kolasiński
    (2026), 3.6 and 4.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormDifferentialLocal
  NormDifferentialFiniteCalculus NormClassOneUP NormClassOneFiniteAssembly
  NormClassOneComposition NormClassOneRestriction NormClassOneLinear
  NormRegularity
  NormOpenDomainLaws NormHigherCurveDerivativeUP NormedPrimitiveCell
  NormHigherMultiPartialUP ContinuousMultilinearSealed FiniteCoordinates
  EuclideanScalarCoordinateMaps EuclideanCoordinateTopology
  SymmetricMultiIndices SymmetricMonomialTuples Distributions
  DistributionIteratedDerivative SmoothCompactSet SmoothTestEvaluation
  SmoothFunctionSupport SmoothCompactOpenTubeClosure MetricOpenThickening
  RegularityByParts NormClassOneDirectionalField
  EuclideanDistributionMeasureContext TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableTotalBasic MeasurableTotalRealAddition
  ScalarRemainderMeasurability MeasureStepIntegralIdentification
  RealMetricBackground PartialFunctionBasic SummableRealFunctionUP
  SummableRealArithmetic SummableRealNormed RealSubsetIntegralGraph
  RestrictedIntegralIdentity VectorDaniellPairingMeasurability
  FiniteSignedRealIntegral FiniteMeasureBoundedNorm TotalScalarLpUP
  TotalScalarLpClosure LinfinitySequenceEnvelope MeasureSplit
  MeasureStepIntegralIdentification
  TotalScalarMeasurability RealErrorOrderLimit ExtendedRealOrderLimit
  ExtendedIncreasingLimitSupremum RealScalarOrderLimits
  SmoothingKernelSealed SmoothingDilationSealed LocalUniquenessExample.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevFirstOrderTest SobolevClassicalDerivative MollificationFirstPartial
  LocalMollification MollificationCompactInterior MollificationLoneLocal
  SobolevChainRuleLimits SobolevChainRuleTools SobolevVectorMaps
  MollificationUniformLp.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChainRule.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Local Notation Y := (R_n R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation ey := (@coordinate_basis R k).
Local Notation Zm :=
  (fun i => @ContinuousMultilinear.space R i X R^o NX NS GX GS).
Local Notation evm :=
  (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZNm :=
  (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation test := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX
  GS U hU E ev hE D hD).
Local Notation SubInt A f a :=
  (is_measure_subset_integral Leb (A : set T) (real_total_integrand f) a%:E).
Local Notation alpha i := (gt_one_coordinate_multiindex i).
Local Notation dtest i theta :=
  (Q (symmetric_monomial_tuple ex (alpha i)) theta).

(** Source for [chain_test_support]: a test vanishes outside a compact
    subset of Omega, §7.3, p. 149. *)
Local Lemma chain_test_support (theta : DT) :
  exists K : set XT, compact K /\ K `<=` U /\
    forall x, ~ K x -> test theta x = 0.
Proof.
have [KC hSupport] := smooth_test_support_bound hE theta.
exists (smooth_compact_carrier KC).
split; first exact: smooth_compact_is_compact.
split; first exact: smooth_compact_in_domain.
move=> x hx.
case: (pselect (test theta x = 0))=> // hNotZero; exfalso; apply: hx.
apply: hSupport; split.
- case: (pselect (U x))=> // hn; exfalso; apply: hNotZero.
  exact: (smooth_test_value_outside hE theta hn).
- exact: (@subset_closure XT _ x hNotZero).
Qed.

(** Source for [chain_classical_test_identity]: (7.16) for one test and
    a class one function on Omega, the integration by parts behind
    (7.22), p. 153; local integrability is not needed for one test. *)
Local Lemma chain_classical_test_identity (b : X -> R^o) (P : X -> Hom X R^o)
    (i : 'I_n) (v : X -> R^o) (theta : DT) :
  is_norm_class_one_field NX NS U b P ->
  (forall x, U x -> v x = P x (ex i)) ->
  exists a : R, SubInt U (fun x => b x * test (dtest i theta) x) a /\
    SubInt U (fun x => v x * test theta x) ((-1) ^+ 1 * a).
Proof.
move=> hP hAgree.
have [C0 [L [hCU [hOff hL]]]] := gt_7_22_smooth_test_whole_extension theta.
pose C := smooth_compact_carrier C0.
have hC := smooth_compact_is_compact C0.
have hCT : @compact T C.
  have h := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hC.
  change (@compact T ((fun x : X => x) @` C)) in h.
  by rewrite image_id in h.
have [a [ha hBP]] := @regularity_by_parts R n U C hU hCT hCU b (test theta)
  P L i hP hL hOff.
have hLD x : has_norm_differential NX NS setT (test theta) x (L x).
  exact: (@norm_class_one_differential R X R^o NX NS setT _ _ hL x Logic.I).
have hL0 x : ~ C x -> L x = 0 :=
  @norm_differential_zero_off_compact R X R^o NX NS GX GS C0 _ L hOff hLD x.
exists a; split.
- apply: (@real_subset_integral_total R T Leb U _ _ a%:E _ _).2 ha.
  + move=> x hx.
    have hLU := @norm_differential_restrict R X R^o NX NS setT U
      (test theta) x (L x) (fun _ _ => Logic.I) (@hU x hx) (hLD x).
    by rewrite (@gt_7_22_first_test_derivative R n U hU theta i x (L x) hx hLU).
  move=> x hx.
  have hCx : ~ C x by move=> h; exact: hx (hCU x h).
  by rewrite hL0 // hom_zeroE mulr0.
rewrite expr1 mulN1r.
apply: (@real_subset_integral_total R T Leb U _ _ (-a)%:E _ _).2 hBP.
- by move=> x hx; rewrite hAgree.
move=> x hx.
have hCx : ~ C x by move=> h; exact: hx (hCU x h).
by rewrite hOff // mulr0.
Qed.

Variables (f : Y -> R^o) (Df : Y -> Hom Y R^o).
Hypothesis hf : is_norm_class_one_field NY NS setT f Df.

(** Source for [chain_smooth_composite]: the classical chain rule for
    the smooth approximants f(u_m) in the proof of Lemma 7.5, p. 151;
    Federer 3.1.11. Here u_m has the coordinates g_j and D_i g_j = q_j. *)
Local Lemma chain_smooth_composite (i : 'I_n) (g q : 'I_k -> X -> R) :
  (forall j, norm_class_all_orders GX GS setT (g j)) ->
  (forall j y, has_norm_multi_partial NX evm ZNm setT (g j) (alpha i) y
    (q j y)) ->
  exists P : X -> Hom X R^o,
    is_norm_class_one_field NX NS setT (fun x => f [ffun j => g j x]) P /\
    forall x, P x (ex i) = Df [ffun j => g j x] [ffun j => q j x].
Proof.
move=> hAll hPart.
have hOne j : norm_class_one NX NS setT (g j).
  exact: (@norm_class_firstP R X R^o NX NS GX GS setT (g j)).1 (hAll j 1%N).
pose G x : Y := [ffun j => g j x].
have hGsum x : \sum_j scalar_coefficient_linear_map (ey j) (g j x) = G x.
  rewrite -(euclidean_coordinate_expansion (G x)).
  by apply: eq_bigr=> j _; rewrite /G ffunE.
have hGclass : norm_class_one NX NY setT G.
  apply: (@norm_class_one_domain_agreement R X Y NX NY GX GY setT
    (fun x => \sum_j scalar_coefficient_linear_map (ey j) (g j x)) G).
    by move=> x _; exact: hGsum.
  apply: (@norm_class_one_finite_sum R X Y NX NY GX GY setT
    (fun x _ => @norm_full_domain_interior R X NX x) 'I_k
    (fun j x => scalar_coefficient_linear_map (ey j) (g j x)))=> j.
  exact: (@norm_class_one_bounded_postcompose R X R^o Y NX NS NY GX GS GY
    setT (g j) (scalar_coefficient_linear_map (ey j))
    (scalar_coefficient_linear_bound GY (ey j)) (hOne j)).
have [DG hDG] := hGclass.
have hDGi x : DG x (ex i) = [ffun j => q j x].
  apply/ffunP=> j; rewrite ffunE.
  have hd := @norm_differential_postcompose R X Y R^o NX NY NS GX setT G x
    (DG x) (euclidean_scalar_coordinate_map j)
    (@norm_class_one_differential R X Y NX NY setT G DG hDG x Logic.I)
    (euclidean_scalar_coordinate_bounded j).
  have e : (fun z => euclidean_scalar_coordinate_map j (G z)) = g j.
    by apply: funext=> z; rewrite /G /= ffunE.
  rewrite e in hd.
  have h := gt_7_3_first_partial_differential hd (hPart j x).
  by rewrite hom_compE in h.
have hComp := @norm_class_one_composite_field R X Y R^o NX NY NS GX GY GS
  setT setT G f DG Df hDG hf.
exists (fun x => hom_comp (Df (G x)) (DG x)); split.
  exact: (@norm_class_one_field_open_restriction R X R^o NX NS
    (fun x => setT x /\ setT (G x)) setT _ _ (fun x _ => conj Logic.I Logic.I)
    (fun x _ => @norm_full_domain_interior R X NX x) hComp).
by move=> x; rewrite hom_compE hDGi.
Qed.

Local Notation RM nu w :=
  (is_measure_measurable_function nu
    (partial_function_total (w : T -> real_line_metric R))).

(** Source for [chain_summable_measurable]: a summable function is
    measurable, Federer 2.4.4. *)
Local Lemma chain_summable_measurable (nu : set T -> \bar R) (w : X -> R) :
  is_measure nu -> summable_real_functions nu w -> RM nu w.
Proof.
move=> hnu [c hc]; apply: (total_scalar_real_measurable hnu).
exact: (real_integrand_measurable_scalar_norm hnu hc.1).
Qed.

(** Source for [chain_pair_measurable]: measurability of x -> Df(a x)(b x)
    for measurable a and b, the derivative Df(u)Du of Lemma 7.5, p. 151;
    Federer 2.3.2. *)
Local Lemma chain_pair_measurable (nu : set T -> \bar R) (a b : X -> Y) :
  is_measure nu -> (forall j, RM nu (fun x => a x j)) ->
  (forall j, RM nu (fun x => b x j)) -> RM nu (fun x => Df (a x) (b x)).
Proof.
move=> hnu ha hb.
have e : (fun x => Df (a x) (b x)) =
    (fun x => \sum_j b x j * Df (a x) (ey j)).
  by apply: funext=> x; rewrite gt_7_5_hom_coordinate_sum.
rewrite e; apply: (gt_7_5_sum_measurable hnu)=> j.
apply: (measurable_total_real_multiply hnu (hb j)).
exact: (@gt_7_5_class_zero_compose_measurable R k T nu hnu
  (fun y => Df y (ey j)) a (gt_7_5_partial_class_zero GY (ey j) hf)
  (gt_7_5_vector_measurable hnu ha)).
Qed.

(** Source for [chain_composite_measurable]: measurability of f(a) for
    measurable a, Lemma 7.5, p. 151; Federer 2.3.2. *)
Local Lemma chain_composite_measurable (nu : set T -> \bar R) (a : X -> Y) :
  is_measure nu -> (forall j, RM nu (fun x => a x j)) ->
  RM nu (fun x => f (a x)).
Proof.
move=> hnu ha.
exact: (gt_7_5_class_zero_compose_measurable hnu (norm_class_one_zero hf)
  (gt_7_5_vector_measurable hnu ha)).
Qed.

(** Source for [chain_compact_constant_integral]: constants are
    integrable on compact subsets of R^n, Federer 2.4.4 and 2.6. *)
Local Lemma chain_compact_constant_integral (K : set XT) (c : R) :
  compact K -> exists a : R, is_measure_integral
    (measure_restrict Leb (K : set T)) (real_total_integrand (fun _ => c))
    a%:E.
Proof.
move=> hK.
have hfin := @euclidean_distribution_measure_compact_finite R n K hK.
have hnu := measure_restrict_is_measure hLeb (K : set T).
have h0 : (0 <= Leb (K : set T))%E := measure_nonnegative hLeb _.
have e : measure_restrict Leb (K : set T) setT =
    (fine (Leb (K : set T)))%:E.
  by rewrite /measure_restrict setIT fineK // ge0_fin_numE.
have h := finite_measure_constant_integral hnu c e.
exists (c * fine (Leb (K : set T))).
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite real_total_integrand_graph.
Qed.

Variable M : R.
Hypothesis hM : forall y j, `|Df y (ey j)| <= M.

(** Source for [chain_partials_bound]: “f' bounded”, Lemma 7.5, p. 151,
    with the bound |M| on the partial derivatives. *)
Local Lemma chain_partials_bound y v : `|Df y v| <= `|M| * \sum_j `|v j|.
Proof.
apply: gt_7_5_hom_partials_bound=> j.
exact: le_trans (hM y j) (ler_norm M).
Qed.

(** Source for [chain_lipschitz]: |f(y) - f(z)| <= sup|f'| |y - z|, as
    in the proof of Lemma 7.5, p. 151. *)
Local Lemma chain_lipschitz y z :
  `|f y - f z| <= `|M| * k%:R * \sum_j `|y j - z j|.
Proof.
apply: (gt_7_5_class_one_lipschitz hf (normr_ge0 M))=> a j.
exact: le_trans (hM a j) (ler_norm M).
Qed.

(** Source for [chain_coordinates_integral]: the integral of
    sum_j |a_j| for summable coordinates a_j, Federer 2.4.4. *)
Local Lemma chain_coordinates_integral (nu : set T -> \bar R) (a : X -> Y) :
  is_measure nu -> (forall j, summable_real_functions nu (fun x => a x j)) ->
  exists c : R, is_measure_integral nu
    (real_total_integrand (fun x => \sum_j `|a x j|)) c%:E.
Proof.
move=> hnu ha.
have /choice [d hd] : forall j : 'I_k, exists c : R, is_measure_integral nu
    (real_total_integrand (fun x => `|a x j|)) c%:E.
  by move=> j; exact: (summable_real_absolute hnu (ha j)).
exists (\sum_j d j).
have hI := @finite_signed_real_sum_integral R T 'I_k nu hnu (index_enum 'I_k)
  (fun j x => `|a x j|) d (fun j _ => hd j).
exact: hI.
Qed.

Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation Lp p w := (total_scalar_lp mu p%:E w).

(** Source for [chain_lp_membership]: the L^p bounds for f(u) and
    Df(u)(W) when f' is bounded and either f(0) = 0, so that
    |f(u)| <= sup|f'| |u|, or f is bounded and Omega has finite measure,
    as needed for f(u) in W^{1,p}, Lemma 7.5, p. 151, and §7.5,
    p. 153. *)
Local Lemma chain_lp_membership (p : R) (a b : X -> Y) :
  1 <= p ->
  f 0 = 0 \/ (exists mass B : R, [/\ 0 <= mass, mu setT = mass%:E &
    forall y, `|f y| <= B]) ->
  (forall j, Lp p (fun x => a x j)) ->
  (forall j, Lp p (fun x => b x j)) ->
  Lp p (fun x => f (a x)) /\ Lp p (fun x => Df (a x) (b x)).
Proof.
move=> hp hcase ha hb.
have hmu := measure_restrict_is_measure hLeb (U : set T).
have hp' : (1 <= p%:E)%E by rewrite lee_fin.
have hSum (c : X -> Y) : (forall j, Lp p (fun x => c x j)) ->
    Lp p (fun x => \sum_j `|c x j|).
  move=> hc.
  have h (s : seq 'I_k) : Lp p (fun x => \sum_(j <- s) `|c x j|).
    elim: s=> [|j s ih].
      have e0 : (fun x => \sum_(j <- [::]) `|c x j|) = (fun _ : X => 0).
        by apply: funext=> x; rewrite big_nil.
      by rewrite e0; exact: (total_scalar_lp_zero hmu hp').
    have e0 : (fun x => \sum_(j0 <- j :: s) `|c x j0|) =
        (fun x => `|c x j| + \sum_(j0 <- s) `|c x j0|).
      by apply: funext=> x; rewrite big_cons.
    rewrite e0; apply: (total_scalar_lp_add hmu _ ih).
    exact: (total_scalar_lp_absolute hmu (hc j)).
  exact: h.
have hRM (c : X -> Y) : (forall j, Lp p (fun x => c x j)) ->
    forall j, RM mu (fun x => c x j).
  by move=> hc j; exact: (total_scalar_real_measurable hmu (hc j).2.1).
have hToScalar (w : X -> R) : RM mu w ->
    is_measure_measurable_function mu (total_scalar_function w).
  move=> hw.
  exact: (real_integrand_measurable_scalar_norm hmu
    (measurable_partial_real_embedding hmu hw)).
split.
  have hFM := hToScalar _ (chain_composite_measurable hmu (hRM a ha)).
  case: hcase=> [hf0|[mass [B [hmass hmE hfB]]]]; last first.
    have hB : 0 <= B := le_trans (normr_ge0 _) (hfB 0).
    have hOff x : ~ setT x -> f (a x) = 0.
      by move=> hx; exfalso; exact: hx Logic.I.
    exact: (@gt_7_1_finite_support_norm_bound R T mu hmu p
      (fun x => f (a x)) setT mass B hp hmass hB
      (measure_measurable_whole hmu) hmE hFM (fun x _ => hfB (a x))
      hOff).1.
  apply: (total_scalar_lp_domination hmu
    (total_scalar_lp_scale hmu (`|M| * k%:R) (hSum a ha))).
    exact: hFM.
  move=> x.
  have h := chain_lipschitz (a x) 0.
  have e0 : \sum_j `|a x j - (0 : Y) j| = \sum_j `|a x j|.
    by apply: eq_bigr=> j _; rewrite ffunE subr0.
  rewrite e0 hf0 subr0 in h.
  apply: le_trans h _; exact: ler_norm.
apply: (total_scalar_lp_domination hmu
  (total_scalar_lp_scale hmu `|M| (hSum b hb))).
  exact: (hToScalar _ (chain_pair_measurable hmu (hRM a ha) (hRM b hb))).
move=> x; apply: le_trans (chain_partials_bound _ _) _; exact: ler_norm.
Qed.

Variables (u W : X -> Y) (i : 'I_n).
Hypothesis hu : forall j,
  has_weak_derivative hU (alpha i) (fun x => u x j) (fun x => W x j).

(** Source for [chain_composite_locally_integrable]: f(u) is locally
    integrable, as part of f(u) in W^1 in Lemma 7.5, p. 151. *)
Local Lemma chain_composite_locally_integrable :
  @locally_integrable R n U (fun x => f (u x)).
Proof.
have hu1 j : @locally_integrable R n U (fun x => u x j).
  by have [h _ _] := hu j.
split.
  apply: (chain_composite_measurable (measure_restrict_is_measure hLeb U))=> j.
  exact: (hu1 j).1.
move=> K hK hKU.
have hnu := measure_restrict_is_measure hLeb (K : set T).
have [c0 hc0] := chain_compact_constant_integral `|f 0| hK.
have [cs hcs] := chain_coordinates_integral hnu (fun j => (hu1 j).2 K hK hKU).
have hB := real_total_integral_add hnu hc0
  (real_total_integral_scale hnu (`|M| * k%:R) hcs).
have hMeas := chain_composite_measurable hnu
  (fun j => chain_summable_measurable hnu ((hu1 j).2 K hK hKU)).
have hPt x : `|f (u x)| <= `|f 0| + `|M| * k%:R * \sum_j `|u x j|.
  have h := chain_lipschitz (u x) 0.
  have e : \sum_j `|u x j - (0 : Y) j| = \sum_j `|u x j|.
    by apply: eq_bigr=> j _; rewrite ffunE subr0.
  rewrite e in h.
  have ef : f (u x) = (f (u x) - f 0) + f 0 by rewrite subrK.
  rewrite {1}ef; apply: le_trans (ler_normD _ _) _.
  by rewrite addrC lerD2l.
have [c [hc _]] := real_total_dominated_integral hnu
  (measurable_partial_real_embedding hnu hMeas) hB hPt.
by exists c.
Qed.

(** Source for [chain_derivative_locally_integrable]: Df(u)(W) is
    locally integrable, as part of f(u) in W^1 in Lemma 7.5, p. 151. *)
Local Lemma chain_derivative_locally_integrable :
  @locally_integrable R n U (fun x => Df (u x) (W x)).
Proof.
have hu1 j : @locally_integrable R n U (fun x => u x j).
  by have [h _ _] := hu j.
have hw1 j : @locally_integrable R n U (fun x => W x j).
  by have [_ h _] := hu j.
split.
  apply: (chain_pair_measurable (measure_restrict_is_measure hLeb U))=> j.
  - exact: (hu1 j).1.
  - exact: (hw1 j).1.
move=> K hK hKU.
have hnu := measure_restrict_is_measure hLeb (K : set T).
have [cs hcs] := chain_coordinates_integral hnu (fun j => (hw1 j).2 K hK hKU).
have hB := real_total_integral_scale hnu `|M| hcs.
have hMeas := chain_pair_measurable hnu
  (fun j => chain_summable_measurable hnu ((hu1 j).2 K hK hKU))
  (fun j => chain_summable_measurable hnu ((hw1 j).2 K hK hKU)).
have [c [hc _]] := real_total_dominated_integral hnu
  (measurable_partial_real_embedding hnu hMeas) hB
  (fun x => chain_partials_bound (u x) (W x)).
by exists c.
Qed.

Local Notation psi :=
  (@SmoothingDilation.value R n (@SmoothingKernel.value R n)).

(** Source for [chain_zero_limit_add]: sums of two real sequences
    tending to zero tend to zero. *)
Local Lemma chain_zero_limit_add (a b : nat -> R) :
  extended_order_limit (fun m => (a m)%:E) 0 ->
  extended_order_limit (fun m => (b m)%:E) 0 ->
  extended_order_limit (fun m => (a m + b m)%:E) 0.
Proof.
move=> ha hb.
have h := @gt_7_5_zero_limit_sum R bool [:: true; false]
  (fun c => if c then a else b) (fun c => if c as c0 return
    extended_order_limit (fun m => ((if c0 then a else b) m)%:E) 0
    then ha else hb).
have e : (fun m => (\sum_(c <- [:: true; false]) (if c then a else b) m)%:E)
    = (fun m => (a m + b m)%:E).
  by apply: funext=> m; rewrite !big_cons big_nil addr0.
by rewrite e in h.
Qed.

(** Source for [chain_test_limit]: the proof of Lemma 7.5, p. 151, for
    one test theta: (7.16) for f(u_m) passes to the limit. *)
Local Lemma chain_test_limit (theta : DT) :
  exists a : R, SubInt U (fun x => f (u x) * test (dtest i theta) x) a /\
    SubInt U (fun x => Df (u x) (W x) * test theta x) ((-1) ^+ 1 * a).
Proof.
have hu1 j : @locally_integrable R n U (fun x => u x j).
  by have [h _ _] := hu j.
have hw1 j : @locally_integrable R n U (fun x => W x j).
  by have [_ h _] := hu j.
have [K1 [hK1 [hK1U hOff1]]] := chain_test_support (dtest i theta).
have [K2 [hK2 [hK2U hOff2]]] := chain_test_support theta.
pose K := K1 `|` K2.
have hK : compact K := compactU hK1 hK2.
have hKU : K `<=` U by move=> x [h|h]; [exact: hK1U | exact: hK2U].
have hOffQ x : ~ K x -> test (dtest i theta) x = 0.
  by move=> hx; apply: hOff1=> h; apply: hx; left.
have hOffT x : ~ K x -> test theta x = 0.
  by move=> hx; apply: hOff2=> h; apply: hx; right.
have hKm : measure_measurable Leb (K : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
pose nu := measure_restrict Leb (K : set T).
have hnu : is_measure nu := measure_restrict_is_measure hLeb (K : set T).
have hToK (w : X -> R) c : is_measure_integral nu (real_total_integrand w) c ->
    is_measure_subset_integral Leb (K : set T) (real_total_integrand w) c.
  exact: (@restricted_integral_zero_extension_iff R T Leb hLeb K _ _ hKm).1.
have hFromK (w : X -> R) c :
    is_measure_subset_integral Leb (K : set T) (real_total_integrand w) c ->
    is_measure_integral nu (real_total_integrand w) c.
  exact: (@restricted_integral_zero_extension_iff R T Leb hLeb K _ _ hKm).2.
pose KS := @Build_smooth_compact_set R X NX GX U K hKU hK.
have [r0 [hr0 hTube]] := @smooth_compact_open_tube_closure R X NX GX n
  ex (@coordinate_basisP R n) U hU KS.
have [hCc hCU] := hTube r0 hr0 (lexx r0).
pose Cl := @closure XT (@metric_open_thickening R XT K r0).
change (compact Cl) in hCc; change (Cl `<=` U) in hCU.
have hNear x y : K x -> NX (y-x) < r0 -> Cl y.
  move=> hx hy; apply: subset_closure; exists x=> //.
  by change (NX (x-y) < r0); rewrite (real_seminorm_subtract GX.1 x y).
have [r1 [hr1 hSeq]] := gt_7_2_mollification_lone_sequence hU hK hKU.
pose rr := Num.min r0 r1.
have hrr : 0 < rr by rewrite lt_min hr0 hr1.
have hrr0 : rr <= r0 by rewrite /rr ge_min lexx.
have hrr1 : rr <= r1 by rewrite /rr ge_min lexx orbT.
pose s m := rr / (m.+2)%:R.
have hs m : 0 < s m by rewrite divr_gt0 // ltr0n.
have hsrr m : s m < rr.
  by rewrite /s ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hs1 m : 0 < s m /\ s m < r1.
  by split; [exact: hs | exact: lt_le_trans (hsrr m) hrr1].
have hsLim eps : 0 < eps -> exists N, forall m, (N <= m)%N -> s m < eps.
  move=> he.
  have hq : 0 <= rr / eps by rewrite divr_ge0 // ltW.
  exists (Num.bound (rr / eps))=> m hm.
  have hN := archi_boundP hq.
  have hm2 : ((Num.bound (rr / eps))%:R <= (m.+2)%:R :> R).
    by rewrite ler_nat; apply: leq_trans hm _; rewrite leqW // leqnSn.
  have hlt : rr / eps < (m.+2)%:R := lt_le_trans hN hm2.
  rewrite ltr_pdivrMr // in hlt.
  by rewrite /s ltr_pdivrMr ?ltr0n // mulrC.
have /choice [GQ hGQ] : forall mj : nat * 'I_k,
    exists gq : (X -> R) * (X -> R),
    [/\ norm_class_all_orders GX GS setT gq.1,
      forall y, has_norm_multi_partial NX evm ZNm setT gq.1 (alpha i) y
        (gq.2 y) &
      forall y, (forall z, NX (z-y) <= s mj.1 -> Cl z) ->
        SubInt U (fun z => u z mj.2 * psi (s mj.1) (y-z)) (gq.1 y) /\
        SubInt U (fun z => W z mj.2 * psi (s mj.1) (y-z)) (gq.2 y)].
  move=> [m j].
  have [g [q [h1 [h2 h3]]]] := @gt_7_3_compact_mollification R n U hU Cl
    (s m) 1%N (alpha i) (fun x => u x j) (fun x => W x j) (hs m) hCc hCU
    (hu j).
  by exists (g, q).
pose g m j := (GQ (m, j)).1.
pose q m j := (GQ (m, j)).2.
have hBall m y : K y -> forall z, NX (z-y) <= s m -> Cl z.
  move=> hy z hz; apply: (hNear y z hy).
  exact: le_lt_trans hz (lt_le_trans (hsrr m) hrr0).
have /choice [du hdu] : forall j : 'I_k, exists d : nat -> R,
    (forall m, SubInt K (fun x => `|g m j x - u x j|) (d m)) /\
    extended_order_limit (fun m => (d m)%:E) 0.
  move=> j.
  apply: (hSeq (fun x => u x j) (fun m => g m j) s (hu1 j) hs1 hsLim).
  move=> m x hx; have [_ _ h3] := hGQ (m, j).
  exact: (h3 x (hBall m x hx)).1.
have /choice [dw hdw] : forall j : 'I_k, exists d : nat -> R,
    (forall m, SubInt K (fun x => `|q m j x - W x j|) (d m)) /\
    extended_order_limit (fun m => (d m)%:E) 0.
  move=> j.
  apply: (hSeq (fun x => W x j) (fun m => q m j) s (hw1 j) hs1 hsLim).
  move=> m x hx; have [_ _ h3] := hGQ (m, j).
  exact: (h3 x (hBall m x hx)).2.
pose e m x := \sum_j `|g m j x - u x j|.
have hEint m : is_measure_integral nu (real_total_integrand (e m))
    (\sum_j du j m)%:E.
  have hI := @finite_signed_real_sum_integral R T 'I_k nu hnu
    (index_enum 'I_k) (fun j x => `|g m j x - u x j|) (fun j => du j m)
    (fun j _ => hFromK _ _ ((hdu j).1 m)).
  exact: hI.
have hElim : extended_order_limit (fun m => (\sum_j du j m)%:E) 0.
  exact: (gt_7_5_zero_limit_sum (index_enum 'I_k) (fun j => (hdu j).2)).
have he0 m x : 0 <= e m x by apply: sumr_ge0=> j _; exact: normr_ge0.
have [sig [hsig hAE]] := gt_7_5_lone_almost_subsequence hnu he0 hEint hElim.
have hsg m : (m <= sig m)%N.
  by elim: m=> [|m ih] //; exact: leq_ltn_trans ih (hsig m).
have hSub (d : nat -> R) : extended_order_limit (fun m => (d m)%:E) 0 ->
    extended_order_limit (fun m => (d (sig m))%:E) 0.
  move=> hd; apply: real_error_extended_order_limit=> eps he.
  have [N hN] := extended_finite_order_limit_error hd he.
  by exists N=> m hm; apply: hN; exact: leq_trans hm (hsg m).
pose Gm m x : Y := [ffun j => g (sig m) j x].
pose Qm m x : Y := [ffun j => q (sig m) j x].
have hAll m j : norm_class_all_orders GX GS setT (g m j).
  by have [h _ _] := hGQ (m, j).
have hPart m j y : has_norm_multi_partial NX evm ZNm setT (g m j) (alpha i) y
    (q m j y).
  by have [_ h _] := hGQ (m, j); exact: h.
have /choice [P hP] : forall m, exists P : X -> Hom X R^o,
    is_norm_class_one_field NX NS setT (fun x => f (Gm m x)) P /\
    forall x, P x (ex i) = Df (Gm m x) (Qm m x).
  move=> m.
  exact: (chain_smooth_composite (hAll (sig m)) (hPart (sig m))).
have /choice [a ha] : forall m, exists a : R,
    SubInt U (fun x => f (Gm m x) * test (dtest i theta) x) a /\
    SubInt U (fun x => Df (Gm m x) (Qm m x) * test theta x) ((-1) ^+ 1 * a).
  move=> m; have [hPm hPi] := hP m.
  have hPU := @norm_class_one_field_open_restriction R X R^o NX NS setT U
    (fun x => f (Gm m x)) (P m) (fun _ _ => Logic.I) hU hPm.
  exact: (chain_classical_test_identity theta hPU (fun x _ => esym (hPi x))).
have hURM j : RM nu (fun x => u x j).
  exact: (chain_summable_measurable hnu ((hu1 j).2 K hK hKU)).
have hWRM j : RM nu (fun x => W x j).
  exact: (chain_summable_measurable hnu ((hw1 j).2 K hK hKU)).
have hgRM m j : RM nu (fun x => g (sig m) j x).
  have [Dg hDg] := (@norm_class_firstP R X R^o NX NS GX GS setT
    (g (sig m) j)).1 (hAll (sig m) j 1%N).
  exact: (gt_7_5_class_zero_measurable (K : set T) (norm_class_one_zero hDg)).
have hGmRM m j : RM nu (fun x => Gm m x j).
  have e0 : (fun x => Gm m x j) = (fun x => g (sig m) j x).
    by apply: funext=> x; rewrite ffunE.
  by rewrite e0; exact: hgRM.
have hGRM m : RM nu (fun x => f (Gm m x)).
  exact: (gt_7_5_class_zero_measurable (K : set T)
    (norm_class_one_zero (hP m).1)).
have hQRM m : RM nu (fun x => Df (Gm m x) (Qm m x)).
  have e0 : (fun x => Df (Gm m x) (Qm m x)) = (fun x => P m x (ex i)).
    by apply: funext=> x; rewrite (hP m).2.
  rewrite e0.
  exact: (gt_7_5_class_zero_measurable (K : set T)
    (gt_7_5_partial_class_zero GX (ex i) (hP m).1)).
have hFuRM : RM nu (fun x => f (u x)) := chain_composite_measurable hnu hURM.
have hDuRM : RM nu (fun x => Df (u x) (W x)) :=
  chain_pair_measurable hnu hURM hWRM.
pose L := `|M| * k%:R.
have hL0 : 0 <= L by rewrite mulr_ge0.
(* the first limit: f(u_m) -> f(u) in L1(K) *)
have /choice [D1 hD1] : forall m, exists c : R,
    is_measure_integral nu
      (real_total_integrand (fun x => `|f (Gm m x) - f (u x)|)) c%:E /\
    `|c| <= L * \sum_j du j (sig m).
  move=> m.
  have hMeas := measurable_partial_real_embedding hnu
    (measurable_total_real_absolute hnu
      (measurable_total_real_subtract hnu (hGRM m) hFuRM)).
  apply: (real_total_dominated_integral hnu hMeas
    (real_total_integral_scale hnu L (hEint (sig m))))=> x.
  rewrite normr_id.
  have h := chain_lipschitz (Gm m x) (u x).
  have e1 : \sum_j `|Gm m x j - u x j| = e (sig m) x.
    by apply: eq_bigr=> j _; rewrite ffunE.
  by rewrite e1 in h.
have hLim1 : extended_order_limit (fun m => (D1 m)%:E) 0.
  apply: (@real_integral_error_comparison_limit R D1
    (fun m => L * \sum_j du j (sig m)) 0).
    by move=> m; rewrite subr0; exact: (hD1 m).2.
  by move: (real_scalar_order_limit L (hSub _ hElim)); rewrite mulr0.
have hfuS : summable_real_functions nu (fun x => f (u x)).
  exact: chain_composite_locally_integrable.2 K hK hKU.
have [b1 [hb1 hab1]] := gt_7_4_support_lone_test_limit hK hKU hOffQ hfuS
  (fun m => hToK _ _ (hD1 m).1) hLim1 (fun m => (ha m).1).
(* the second limit: Df(u_m)(D_i u_m) -> Df(u)(W) in L1(K) *)
pose rho m x := `|Df (Gm m x) (W x) - Df (u x) (W x)|.
have [cW hcW] := chain_coordinates_integral hnu
  (fun j => (hw1 j).2 K hK hKU).
have hRhoMeas m : is_measure_measurable_function nu
    (real_total_integrand (rho m)).
  apply: (measurable_partial_real_embedding hnu).
  apply: (measurable_total_real_absolute hnu).
  apply: (measurable_total_real_subtract hnu _ hDuRM).
  exact: (@chain_pair_measurable nu (Gm m) W hnu (hGmRM m) hWRM).
have hRhoBound m x : `|rho m x| <= (`|M| + `|M|) * \sum_j `|W x j|.
  rewrite normr_id mulrDl.
  apply: le_trans (ler_normB _ _) _.
  exact: lerD (chain_partials_bound _ _) (chain_partials_bound _ _).
have hRhoAE : measure_almost_everywhere nu
    [set x | extended_order_limit (fun m => (rho m x)%:E) 0].
  apply: (measure_almost_everywhere_mono hnu _ hAE)=> x hx.
  apply: real_error_extended_order_limit=> eps heps.
  have hW0 : 0 <= NY (W x) := real_seminorm_nonnegative GY.1 _.
  have hpos : 0 < NY (W x) + 1 by lra.
  have he' : 0 < eps / (NY (W x) + 1) by rewrite divr_gt0.
  have [d [hd hCont]] := norm_class_one_continuity hf (Logic.I : setT (u x))
    he'.
  have [N hN] := extended_finite_order_limit_error hx hd.
  exists N=> m hm.
  have hsmall : NY (Gm m x - u x) < d.
    apply: le_lt_trans (gt_7_5_norm_le_coordinate_sum _) _.
    have e1 : \sum_j `|(Gm m x - u x) j| = e (sig m) x.
      by apply: eq_bigr=> j _; rewrite !ffunE.
    rewrite e1; have h := hN m hm.
    by rewrite subr0 ger0_norm // in h.
  have h := hCont (Gm m x - u x) Logic.I hsmall (W x).
  have eG : u x + (Gm m x - u x) = Gm m x by rewrite addrC subrK.
  rewrite eG in h.
  change (is_true (`|Df (Gm m x) (W x) - Df (u x) (W x)| <=
    eps / (NY (W x) + 1) * NY (W x))) in h.
  rewrite subr0 /rho normr_id; apply: le_lt_trans h _.
  have hlt : eps / (NY (W x) + 1) * NY (W x) <
      eps / (NY (W x) + 1) * (NY (W x) + 1).
    by rewrite ltr_pM2l //; lra.
  by rewrite divfK ?gt_eqF // in hlt.
have [R2 [hR2 hR2lim]] := gt_7_5_dominated_zero_limit hnu
  (real_total_integral_scale hnu (`|M| + `|M|) hcW) hRhoMeas hRhoBound
  hRhoAE.
have hQint m : is_measure_integral nu
    (real_total_integrand (fun x => \sum_j `|q (sig m) j x - W x j|))
    (\sum_j dw j (sig m))%:E.
  have hI := @finite_signed_real_sum_integral R T 'I_k nu hnu
    (index_enum 'I_k) (fun j x => `|q (sig m) j x - W x j|)
    (fun j => dw j (sig m)) (fun j _ => hFromK _ _ ((hdw j).1 (sig m))).
  exact: hI.
have /choice [D2 hD2] : forall m, exists c : R,
    is_measure_integral nu (real_total_integrand
      (fun x => `|Df (Gm m x) (Qm m x) - Df (u x) (W x)|)) c%:E /\
    `|c| <= `|M| * \sum_j dw j (sig m) + R2 m.
  move=> m.
  have hMeas := measurable_partial_real_embedding hnu
    (measurable_total_real_absolute hnu
      (measurable_total_real_subtract hnu (hQRM m) hDuRM)).
  apply: (real_total_dominated_integral hnu hMeas
    (real_total_integral_add hnu
      (real_total_integral_scale hnu `|M| (hQint m)) (hR2 m)))=> x.
  rewrite normr_id.
  have eD : Df (Gm m x) (Qm m x) - Df (u x) (W x) =
      Df (Gm m x) (Qm m x - W x) +
      (Df (Gm m x) (W x) - Df (u x) (W x)).
    by rewrite linearB /= addrA subrK.
  rewrite eD; apply: le_trans (ler_normD _ _) _.
  apply: lerD; last by rewrite /rho.
  apply: le_trans (chain_partials_bound _ _) _.
  apply: ler_wpM2l; first exact: normr_ge0.
  by apply: ler_sum=> j _; rewrite !ffunE.
have hLim2 : extended_order_limit (fun m => (D2 m)%:E) 0.
  apply: (@real_integral_error_comparison_limit R D2
    (fun m => `|M| * \sum_j dw j (sig m) + R2 m) 0).
    by move=> m; rewrite subr0; exact: (hD2 m).2.
  apply: chain_zero_limit_add hR2lim.
  have hDW : extended_order_limit (fun m => (\sum_j dw j m)%:E) 0.
    exact: (gt_7_5_zero_limit_sum (index_enum 'I_k) (fun j => (hdw j).2)).
  by move: (real_scalar_order_limit `|M| (hSub _ hDW)); rewrite mulr0.
have hDuS : summable_real_functions nu (fun x => Df (u x) (W x)).
  exact: chain_derivative_locally_integrable.2 K hK hKU.
have [b2 [hb2 hab2]] := gt_7_4_support_lone_test_limit hK hKU hOffT hDuS
  (fun m => hToK _ _ (hD2 m).1) hLim2 (fun m => (ha m).2).
have he := EFin_inj (extended_order_limit_unique hab2
  (real_scalar_order_limit ((-1) ^+ 1) hab1)).
by exists b1; split=> //; rewrite -he.
Qed.

(** Source for [chain_weak_derivative]: Lemma 7.5, p. 151, for maps
    into R^k and one direction i. *)
Local Lemma chain_weak_derivative :
  has_weak_derivative hU (alpha i) (fun x => f (u x))
    (fun x => Df (u x) (W x)).
Proof.
split; [exact: chain_composite_locally_integrable |
  exact: chain_derivative_locally_integrable | exact: chain_test_limit].
Qed.
End ChainRule.

Section ChainRuleStatements.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ex := (@coordinate_basis R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.

(** Source for [gt_7_5_chain_rule_coordinates]: Lemma 7.5, p. 151, and
    its proof, applied to maps into R^k and one direction i: if f is of
    class 1 on R^k with partial derivatives bounded by M and the
    coordinates u_j have the weak derivatives D_i u_j = W_j, then
    D_i(f(u)) = Df(u)(W). Asserted in Kolasiński (2026), 3.6 and 4.7. *)
Theorem gt_7_5_chain_rule_coordinates (k : nat) (f : R_n R k -> R^o)
    (Df : R_n R k -> Hom (R_n R k) R^o) (M : R) (u W : X -> R_n R k)
    (i : 'I_n) :
  is_norm_class_one_field (inner_norm (@euclidean_inner_productP R k)) NS
    setT f Df ->
  (forall y j, `|Df y (@coordinate_basis R k j)| <= M) ->
  (forall j, has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => u x j) (fun x => W x j)) ->
  has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => f (u x)) (fun x => Df (u x) (W x)).
Proof. by move=> hf hM hu; exact: (chain_weak_derivative hf hM hu). Qed.

(** Source for [gt_7_5_vector_chain_rule]: Lemma 7.5, p. 151, for a
    weakly differentiable map u into R^k in the sense of
    SobolevVectorMaps.v: D_i(f(u))(x) = Df(u(x))(Du(x)(e_i)). Asserted in
    Kolasiński (2026), 3.6 and 4.7. *)
Theorem gt_7_5_vector_chain_rule (k : nat) (f : R_n R k -> R^o)
    (Df : R_n R k -> Hom (R_n R k) R^o) (M : R) (u : X -> R_n R k)
    (Du : X -> Hom X (R_n R k)) :
  is_norm_class_one_field (inner_norm (@euclidean_inner_productP R k)) NS
    setT f Df ->
  (forall y j, `|Df y (@coordinate_basis R k j)| <= M) ->
  has_vector_weak_differential hU u Du ->
  forall i : 'I_n, has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => f (u x)) (fun x => Df (u x) (Du x (ex i))).
Proof.
move=> hf hM hu i.
exact: (gt_7_5_chain_rule_coordinates hf hM (fun j => hu i j)).
Qed.

(** Source for [gt_7_5_chain_rule]: Lemma 7.5, p. 151: for f in C^1(R)
    with f' bounded and u with the weak derivative D_i u = w, the
    composite f(u) has the weak derivative D_i(f(u)) = f'(u) w. The
    derivative f'(t) is Df(t)(1). *)
Theorem gt_7_5_chain_rule (f : R^o -> R^o) (Df : R^o -> Hom R^o R^o) (M : R)
    (u w : X -> R) (i : 'I_n) :
  is_norm_class_one_field NS NS setT f Df -> (forall t, `|Df t 1| <= M) ->
  has_weak_derivative hU (gt_one_coordinate_multiindex i) u w ->
  has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => f (u x)) (fun x => Df (u x) 1 * w x).
Proof.
move=> hf hM hu.
pose N1 := inner_norm (@euclidean_inner_productP R 1).
pose G1 := inner_norm_real_norm (@euclidean_inner_productP R 1).
pose c0 := @euclidean_scalar_coordinate_map R 1 ord0.
have hc0 : is_norm_class_one_field N1 NS setT c0 (fun _ => c0).
  exact: (@norm_class_one_linear_field R (R_n R 1) R^o N1 NS G1 GS setT c0
    (fun x _ => @norm_full_domain_interior R (R_n R 1) N1 x)
    (euclidean_scalar_coordinate_bounded ord0)).
have hComp := @norm_class_one_composite_field R (R_n R 1) R^o R^o N1 NS NS
  G1 GS GS setT setT c0 f (fun _ => c0) Df hc0 hf.
have hf1 := @norm_class_one_field_open_restriction R (R_n R 1) R^o N1 NS
  (fun y => setT y /\ setT (c0 y)) setT _ _ (fun y _ => conj Logic.I Logic.I)
  (fun y _ => @norm_full_domain_interior R (R_n R 1) N1 y) hComp.
have hc0E (y : R_n R 1) : c0 y = y ord0 by [].
have hM1 y (j : 'I_1) :
    `|hom_comp (Df (c0 y)) c0 (@coordinate_basis R 1 j)| <= M.
  rewrite hom_compE !hc0E /coordinate_basis ffunE (ord1 j) eqxx.
  exact: hM.
pose u1 x : R_n R 1 := [ffun _ => u x].
pose W1 x : R_n R 1 := [ffun _ => w x].
have hu1 j : has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => u1 x j) (fun x => W1 x j).
  have e1 : (fun x => u1 x j) = u by apply: funext=> x; rewrite ffunE.
  have e2 : (fun x => W1 x j) = w by apply: funext=> x; rewrite ffunE.
  by rewrite e1 e2.
have h := gt_7_5_chain_rule_coordinates hf1 hM1 hu1.
have e1 : (fun x => f (c0 (u1 x))) = (fun x => f (u x)).
  by apply: funext=> x; rewrite hc0E ffunE.
have e2 : (fun x => hom_comp (Df (c0 (u1 x))) c0 (W1 x)) =
    (fun x => Df (u x) 1 * w x).
  apply: funext=> x; rewrite hom_compE !hc0E !ffunE.
  have es : (w x : R^o) = w x *: (1 : R^o) by rewrite /GRing.scale /= mulr1.
  by rewrite {1}es linearZ /= mulrC.
by rewrite e1 e2 in h.
Qed.
(** Source for [gt_7_5_vector_chain_rule_lp]: Lemma 7.5, p. 151, with
    §7.5, p. 153: if f(0) = 0, f is of class 1 with bounded partial
    derivatives and u is in W^{1,p}(Omega; R^k), then f(u) is in
    W^{1,p}(Omega) with D_i(f(u)) = Df(u)(Du(e_i)). Used in Kolasiński
    (2026), 4.7. *)
Theorem gt_7_5_vector_chain_rule_lp (k : nat) (p : R) (f : R_n R k -> R^o)
    (Df : R_n R k -> Hom (R_n R k) R^o) (M : R) (u : X -> R_n R k)
    (Du : X -> Hom X (R_n R k)) :
  is_norm_class_one_field (inner_norm (@euclidean_inner_productP R k)) NS
    setT f Df ->
  (forall y j, `|Df y (@coordinate_basis R k j)| <= M) ->
  f 0 = 0 -> 1 <= p -> is_vector_sobolev_map hU p u Du ->
  total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
    (U : set (inner_metric_space hX))) p%:E (fun x => f (u x)) /\
  forall i : 'I_n,
    has_weak_derivative hU (gt_one_coordinate_multiindex i)
      (fun x => f (u x)) (fun x => Df (u x) (Du x (ex i))) /\
    total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
      (U : set (inner_metric_space hX))) p%:E
      (fun x => Df (u x) (Du x (ex i))).
Proof.
move=> hf hM hf0 hp [hDu hLp].
have ha j : total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
    (U : set (inner_metric_space hX))) p%:E (fun x => u x j).
  exact: (hLp j).1.
split; first exact: (chain_lp_membership hf hM hp (or_introl hf0) ha ha).1.
move=> i; split; first exact: (gt_7_5_vector_chain_rule hf hM hDu i).
have hb j : total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
    (U : set (inner_metric_space hX))) p%:E (fun x => Du x (ex i) j).
  exact: ((hLp j).2 i).
exact: (chain_lp_membership hf hM hp (or_introl hf0) ha hb).2.
Qed.
(** Source for [gt_7_5_vector_chain_rule_lp_bounded]: Lemma 7.5, p. 151,
    with §7.5, p. 153: if f is bounded and of class 1 with bounded
    partial derivatives, Omega has finite measure and u is in
    W^{1,p}(Omega; R^k), then f(u) is in W^{1,p}(Omega) with
    D_i(f(u)) = Df(u)(Du(e_i)). *)
Theorem gt_7_5_vector_chain_rule_lp_bounded (k : nat) (p mass B : R)
    (f : R_n R k -> R^o) (Df : R_n R k -> Hom (R_n R k) R^o) (M : R)
    (u : X -> R_n R k) (Du : X -> Hom X (R_n R k)) :
  is_norm_class_one_field (inner_norm (@euclidean_inner_productP R k)) NS
    setT f Df ->
  (forall y j, `|Df y (@coordinate_basis R k j)| <= M) ->
  (forall y, `|f y| <= B) -> 1 <= p -> 0 <= mass ->
  measure_restrict (@euclidean_lebesgue_measure R n)
    (U : set (inner_metric_space hX)) setT = mass%:E ->
  is_vector_sobolev_map hU p u Du ->
  total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
    (U : set (inner_metric_space hX))) p%:E (fun x => f (u x)) /\
  forall i : 'I_n,
    has_weak_derivative hU (gt_one_coordinate_multiindex i)
      (fun x => f (u x)) (fun x => Df (u x) (Du x (ex i))) /\
    total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
      (U : set (inner_metric_space hX))) p%:E
      (fun x => Df (u x) (Du x (ex i))).
Proof.
move=> hf hM hfB hp hmass hmE [hDu hLp].
have hcase : f 0 = 0 \/ (exists mass B : R, [/\ 0 <= mass,
    measure_restrict (@euclidean_lebesgue_measure R n)
      (U : set (inner_metric_space hX)) setT = mass%:E &
    forall y, `|f y| <= B]).
  by right; exists mass, B.
have ha j : total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
    (U : set (inner_metric_space hX))) p%:E (fun x => u x j).
  exact: (hLp j).1.
split; first exact: (chain_lp_membership hf hM hp hcase ha ha).1.
move=> i; split; first exact: (gt_7_5_vector_chain_rule hf hM hDu i).
have hb j : total_scalar_lp (measure_restrict (@euclidean_lebesgue_measure R n)
    (U : set (inner_metric_space hX))) p%:E (fun x => Du x (ex i) j).
  exact: ((hLp j).2 i).
exact: (chain_lp_membership hf hM hp hcase ha hb).2.
Qed.
End ChainRuleStatements.
