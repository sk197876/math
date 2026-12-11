(** Gilbarg and Trudinger (2001), the proof of Lemma 7.6, p. 152: the
    passage to the limit eps -> 0 in (7.16). If F_m has the weak
    derivative V_m, F_m -> u and V_m -> v pointwise, and the errors are
    dominated by locally integrable functions, then u has the weak
    derivative v, by the dominated convergence theorem on the support
    of each test (Federer 2.4.9). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormOpenDomainLaws
  FiniteCoordinates SymmetricMultiIndices SymmetricMonomialTuples
  Distributions DistributionIteratedDerivative SmoothCompactSet
  SmoothTestEvaluation SmoothFunctionSupport
  EuclideanDistributionMeasureContext TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableTotalBasic MeasurableTotalRealAddition
  MeasurableTotalLimits ScalarRemainderMeasurability RealMetricBackground
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph RestrictedIntegralIdentity
  VectorDaniellPairingMeasurability FiniteSignedRealIntegral
  FiniteMeasureBoundedNorm TotalScalarMeasurability RealErrorOrderLimit
  ExtendedRealOrderLimit RealScalarOrderLimits LocalUniquenessExample
  SummableRealNormed MeasureStepIntegralIdentification
  ExtendedIncreasingLimitSupremum.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevChainRuleLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDominatedLimit.
Variables (R : realType) (n : nat).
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
Local Notation RM nu w :=
  (is_measure_measurable_function nu
    (partial_function_total (w : T -> real_line_metric R))).
Local Notation LI w := (@locally_integrable R n U w).

Local Lemma summable_measurable (nu : set T -> \bar R) (w : X -> R) :
  is_measure nu -> summable_real_functions nu w -> RM nu w.
Proof.
move=> hnu [c hc]; apply: (total_scalar_real_measurable hnu).
exact: (real_integrand_measurable_scalar_norm hnu hc.1).
Qed.

Local Lemma test_support (theta : DT) :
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

(** Source for [gt_7_6_constant_locally_integrable]: constants are
    locally integrable, §7.3, p. 149; Federer 2.4.4 and 2.6. *)
Lemma gt_7_6_constant_locally_integrable (c : R) : LI (fun _ => c).
Proof.
split.
  exact: (measurable_total_constant (measure_restrict_is_measure hLeb U)).
move=> K hK _.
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

(** Source for [gt_7_6_absolute_locally_integrable]: |w| is locally
    integrable with w, §7.3, p. 149; Federer 2.4.4. *)
Lemma gt_7_6_absolute_locally_integrable (w : X -> R) :
  LI w -> LI (fun x => `|w x|).
Proof.
move=> [hw hK]; split.
  exact: (measurable_total_real_absolute
    (measure_restrict_is_measure hLeb U) hw).
move=> K hKc hKU.
exact: (summable_real_absolute (measure_restrict_is_measure hLeb (K : set T))
  (hK K hKc hKU)).
Qed.

Local Lemma limit_locally_integrable (F : nat -> X -> R) (u G : X -> R) :
  (forall m, LI (F m)) -> LI G ->
  (forall m x, `|F m x - u x| <= G x) ->
  (forall x eps, 0 < eps ->
    exists N, forall m, (N <= m)%N -> `|F m x - u x| < eps) ->
  LI u.
Proof.
move=> hF hG hFG hconv.
have hlim (nu : set T -> \bar R) : is_measure nu ->
    (forall m, RM nu (F m)) -> RM nu u.
  move=> hnu hFm.
  apply: (@measurable_total_functions_almost_limit R T (real_line_metric R)
    nu hnu (fun m x => (F m x : real_line_metric R)) (u : T -> _) setT hFm
    (measure_almost_everywhere_true hnu)).
  move=> x _; apply: real_line_cvg_eps=> eps heps.
  exact: hconv x eps heps.
split.
  apply: (hlim _ (measure_restrict_is_measure hLeb U))=> m.
  exact: (hF m).1.
move=> K hK hKU.
have hnu := measure_restrict_is_measure hLeb (K : set T).
have hFK m := (hF m).2 K hK hKU.
have hum := hlim _ hnu (fun m => summable_measurable hnu (hFK m)).
have [c0 hc0] := summable_real_absolute hnu (hFK 0%N).
have [cG hcG] := hG.2 K hK hKU.
have hB := real_total_integral_add hnu hc0 hcG.
have hPt x : `|u x| <= `|F 0%N x| + G x.
  have e : u x = F 0%N x - (F 0%N x - u x).
    by rewrite opprB addrCA subrr addr0.
  rewrite {1}e; apply: le_trans (ler_normB _ _) _.
  by rewrite lerD2l; exact: hFG.
have [c [hc _]] := real_total_dominated_integral hnu
  (measurable_partial_real_embedding hnu hum) hB hPt.
by exists c.
Qed.

Local Lemma error_limit (F : nat -> X -> R) (u G : X -> R) (K : set XT) :
  compact K -> K `<=` U -> (forall m, LI (F m)) -> LI u -> LI G ->
  (forall m x, `|F m x - u x| <= G x) ->
  (forall x eps, 0 < eps ->
    exists N, forall m, (N <= m)%N -> `|F m x - u x| < eps) ->
  exists d : nat -> R,
    (forall m, SubInt K (fun x => `|F m x - u x|) (d m)) /\
    extended_order_limit (fun m => (d m)%:E) 0.
Proof.
move=> hK hKU hF hu hG hFG hconv.
have hKm : measure_measurable Leb (K : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
pose nu := measure_restrict Leb (K : set T).
have hnu : is_measure nu := measure_restrict_is_measure hLeb (K : set T).
have [cG hcG] := hG.2 K hK hKU.
have hum := summable_measurable hnu (hu.2 K hK hKU).
have hMeas m : is_measure_measurable_function nu
    (real_total_integrand (fun x => `|F m x - u x|)).
  apply: (measurable_partial_real_embedding hnu).
  apply: (measurable_total_real_absolute hnu).
  apply: (measurable_total_real_subtract hnu _ hum).
  exact: (summable_measurable hnu ((hF m).2 K hK hKU)).
have hAE : measure_almost_everywhere nu
    [set x | extended_order_limit (fun m => (`|F m x - u x|)%:E) 0].
  apply: (measure_almost_everywhere_mono hnu _
    (measure_almost_everywhere_true hnu))=> x _.
  apply: real_error_extended_order_limit=> eps heps.
  have [N hN] := hconv x eps heps.
  by exists N=> m hm; rewrite subr0 normr_id; exact: hN.
have hBnd m x : `| `|F m x - u x| | <= G x.
  by rewrite normr_id; exact: hFG.
have [d [hd hlim]] := gt_7_5_dominated_zero_limit hnu hcG hMeas hBnd hAE.
exists d; split=> // m.
exact: (@restricted_integral_zero_extension_iff R T Leb hLeb K _ _ hKm).1
  (hd m).
Qed.

(** Source for [gt_7_6_weak_derivative_dominated_limit]: the passage to
    the limit in (7.16) in the proof of Lemma 7.6, p. 152, by dominated
    convergence (Federer 2.4.9). *)
Theorem gt_7_6_weak_derivative_dominated_limit (i : 'I_n)
    (F V : nat -> X -> R) (u v G H : X -> R) :
  LI G -> LI H ->
  (forall m x, `|F m x - u x| <= G x) ->
  (forall m x, `|V m x - v x| <= H x) ->
  (forall x eps, 0 < eps ->
    exists N, forall m, (N <= m)%N -> `|F m x - u x| < eps) ->
  (forall x eps, 0 < eps ->
    exists N, forall m, (N <= m)%N -> `|V m x - v x| < eps) ->
  (forall m, has_weak_derivative hU (alpha i) (F m) (V m)) ->
  has_weak_derivative hU (alpha i) u v.
Proof.
move=> hG hH hFG hVH hFc hVc hD.
have hF m : LI (F m) by have [h _ _] := hD m.
have hV m : LI (V m) by have [_ h _] := hD m.
have hu := limit_locally_integrable hF hG hFG hFc.
have hv := limit_locally_integrable hV hH hVH hVc.
split=> // theta.
have [K1 [hK1 [hK1U hOff1]]] := test_support (dtest i theta).
have [K2 [hK2 [hK2U hOff2]]] := test_support theta.
have /choice [a ha] : forall m, exists a : R,
    SubInt U (fun x => F m x * test (dtest i theta) x) a /\
    SubInt U (fun x => V m x * test theta x) ((-1) ^+ 1 * a).
  by move=> m; have [_ _ h] := hD m; exact: h theta.
have [d1 [hd1 hd1lim]] := error_limit hK1 hK1U hF hu hG hFG hFc.
have [d2 [hd2 hd2lim]] := error_limit hK2 hK2U hV hv hH hVH hVc.
have [b1 [hb1 hab1]] := gt_7_4_support_lone_test_limit hK1 hK1U hOff1
  (hu.2 K1 hK1 hK1U) hd1 hd1lim (fun m => (ha m).1).
have [b2 [hb2 hab2]] := gt_7_4_support_lone_test_limit hK2 hK2U hOff2
  (hv.2 K2 hK2 hK2U) hd2 hd2lim (fun m => (ha m).2).
have he := EFin_inj (extended_order_limit_unique hab2
  (real_scalar_order_limit ((-1) ^+ 1) hab1)).
by exists b1; split=> //; rewrite -he.
Qed.

End WeakDominatedLimit.
