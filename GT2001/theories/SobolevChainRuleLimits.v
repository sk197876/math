(** Gilbarg and Trudinger (2001), proof of Lemma 7.5, pp. 151–152.
    Two limit steps of that proof. The integrals of (7.16) against a
    fixed test pass to the limit when the functions converge in L1 on a
    compact set outside which the test vanishes (the implication of
    Theorem 7.4, p. 150, used there), and a sequence converging to zero
    in L1 has a subsequence converging to zero almost everywhere (“A
    subsequence of {u_m} ... must converge a.e.”, p. 151). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP FiniteCoordinates
  SymmetricMultiIndices Distributions MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  MeasurableFunctionUP MeasurableTotalRealAddition RealMetricBackground
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph SmoothCompactSet SmoothTestEvaluation
  SmoothFunctionSupport NormRegularity NormOpenDomainLaws
  NormCompactFunctionBound TestZeroExtensionSealed
  EllipticLocalConvolutionTests EuclideanDistributionMeasureContext
  TopologicalBorel SmoothCompactTestMeasurable RestrictedIntegralIdentity
  RestrictedFunctionMeasurability SummableRealNormed TotalScalarPairing
  PartialScalarProduct MeasurableGraphEquivalence
  VectorDaniellPairingMeasurability RealErrorOrderLimit
  ExtendedRealOrderLimit RealScalarOrderLimits ScalarNormMetricCompleteness
  LocalUniquenessExample MeasureAlmostUP MeasureAlmostBasic
  MeasureConvergenceUP MeasureConvergentSubsequence MeasureLpConvergence
  MeasureLpNormAlmostEquality MeasureLpNormUP
  SeparableTargetNormedMeasurability MeasurableNormedFunctionUP
  MeasurableNormedDifference MeasurableNormedBasic PartialFunctionUP
  PartialFunctionLimitUP
  PartialNormedArithmetic NormSequenceLowerLimit RealPower TotalScalarLpUP
  TotalLoneSummability MeasureBoundedConvergence PartialDominatedConvergence
  PartialExtendedOrderLoci PartialAbsolutePartsGraph.
From GT2001 Require Import WeakDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SupportTestLimit.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation test := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o _ _ GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o _ _ GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o _ _ GX GS U hU).

(** Source for [gt_7_4_support_lone_test_limit]: the passage from
    L1 convergence to the integrals of (7.16) in Theorem 7.4, p. 150,
    as used in the proof of Lemma 7.5, p. 151. Only convergence on a
    compact set K outside which the test vanishes is required. *)
Lemma gt_7_4_support_lone_test_limit (K : set XT) (u : nat -> X -> R)
    (v : X -> R) (phi : DT) (a d : nat -> R) :
  compact K -> K `<=` U -> (forall x, ~ K x -> test phi x = 0) ->
  summable_real_functions (measure_restrict Leb (K : set T)) v ->
  (forall j, is_measure_subset_integral Leb (K : set T)
    (real_total_integrand (fun x => `|u j x - v x|)) (d j)%:E) ->
  extended_order_limit (fun j => (d j)%:E) 0 ->
  (forall j, is_measure_subset_integral Leb (U : set T)
    (real_total_integrand (fun x => u j x * test phi x)) (a j)%:E) ->
  exists b : R, is_measure_subset_integral Leb (U : set T)
    (real_total_integrand (fun x => v x * test phi x)) b%:E /\
    extended_order_limit (fun j => (a j)%:E) b%:E.
Proof.
move=> hK hKU hOff hVS hErrors hErrorLimit hActions.
have hKmeas := @euclidean_distribution_measure_borel R n K
  (closed_borel_set (compact_closed (@metric_hausdorff R XT) hK)).
pose nu := measure_restrict Leb (K : set T).
have hNu := measure_restrict_is_measure hLeb K.
pose hFull := fun x (_ : True) => @norm_full_domain_interior R X NX x.
pose ef := @distribution_smooth_space R X R^o NX (fun s : R^o => `|s|) GX GS
  setT hFull.
pose evf := @distribution_smooth_value R X R^o NX (fun s : R^o => `|s|) GX GS
  setT hFull.
pose hEf := @distribution_smooth_laws R X R^o NX (fun s : R^o => `|s|) GX GS
  setT hFull.
pose J := @TestZeroExtension.operator R X R^o NX (fun s : R^o => `|s|) GX GS
  U setT hFull (fun _ _ => Logic.I) E ef ev evf hE hEf.
have hPhi := @smooth_test_value_measurable R X R^o NX (fun s : R^o => `|s|)
  GX GS Leb hLeb (@euclidean_distribution_measure_open R n) ef evf hEf (J phi).
have eTest := @elliptic_test_extension_value R n U hU phi.
change (smooth_test_value hEf (J phi) = test phi) in eTest.
rewrite eTest in hPhi.
have hPhiK := @measurable_function_for_restricted_measure R T
  (real_norm_metric_space GS) Leb hLeb K _ hPhi.
have [M [hM hBound]] := @norm_class_zero_compact_bounded R X R^o NX
  (fun s : R^o => `|s|) GX GS U K (test phi) hK hKU
  (norm_class_continuous (smooth_test_value_smooth hE phi 0%N)).
have hBoundAll x : `|test phi x| <= M.
  case: (pselect (K x))=> hx; first exact: hBound.
  by rewrite hOff // normr0 ltW.
pose pair (w : X -> R) := real_total_integrand (fun x => w x * test phi x).
have hMove w b : is_measure_subset_integral Leb (U : set T) (pair w) b <->
    is_measure_integral nu (pair w) b.
  have hZero x : ~ K x -> w x * test phi x = 0.
    by move=> hx; rewrite hOff // mulr0.
  have hZeroU x : ~ U x -> w x * test phi x = 0.
    by move=> hx; apply: hZero=> hxK; exact: hx (hKU x hxK).
  rewrite (@real_subset_integral_total R T Leb U _ _ b (fun _ _ => erefl _)
    hZeroU).
  rewrite (@restricted_integral_zero_extension_iff R T Leb hLeb K _ _ hKmeas).
  symmetry.
  exact: (@real_subset_integral_total R T Leb K _ _ b (fun _ _ => erefl _)
    hZero).
have hDom w x : `|w x * test phi x| <= M * `|w x|.
  rewrite normrM (mulrC M); exact: (ler_wpM2l (normr_ge0 _) (hBoundAll x)).
have [dV hdV] := summable_real_absolute hNu hVS.
have [cV hcV] := hVS.
have hVMeas := @real_integrand_measurable_scalar_norm R T nu hNu v hcV.1.
have hProd := @measurable_scalar_product R T nu hNu _ _ hVMeas hPhiK.
have hVP : is_measure_measurable_function nu (pair v).
  exact: (measurable_function_graph_equivalent
    (total_scalar_product_integrand_graph v (test phi)) hProd).
have [b [hb _]] := real_total_dominated_integral hNu hVP
  (@real_total_integral_scale R T nu hNu _ dV M hdV) (hDom v).
exists b; split; first exact: (hMove v b%:E).2 hb.
have hDelta j : `|a j - b| <= M * d j.
  have hu := (hMove (u j) (a j)%:E).1 (hActions j).
  have hSub := real_total_integral_subtract hNu hu hb.
  have e : (fun x => u j x * test phi x - v x * test phi x) =
      (fun x => (u j x - v x) * test phi x).
    by apply: funext=> x; rewrite mulrBl.
  rewrite e in hSub.
  have hErr := (@restricted_integral_zero_extension_iff R T Leb hLeb K _ _
    hKmeas).2 (hErrors j).
  have hBig := @real_total_integral_scale R T nu hNu _ (d j) M hErr.
  have [c [hc hB]] := real_total_dominated_integral hNu hSub.1 hBig
    (hDom (fun x => u j x - v x)).
  by rewrite (EFin_inj (measure_integral_unique hSub hc)).
apply: real_integral_error_comparison_limit hDelta _.
by move: (real_scalar_order_limit M hErrorLimit); rewrite mulr0.
Qed.
End SupportTestLimit.

Section AlmostSubsequence.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation V := R^o.
Local Notation N := (fun z : V => `|z|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation F f := (total_scalar_function f).

(** Source for [gt_7_5_lone_almost_subsequence]: the proof of
    Lemma 7.5, p. 151: “A subsequence of {u_m} ... must converge a.e.”.
    Nonnegative functions whose integrals tend to zero have a
    subsequence tending to zero almost everywhere; Federer 2.3.8 and
    convergence in measure supply the subsequence. *)
Lemma gt_7_5_lone_almost_subsequence (e : nat -> X -> R) (d : nat -> R) :
  (forall m x, 0 <= e m x) ->
  (forall m, is_measure_integral mu (real_total_integrand (e m)) (d m)%:E) ->
  extended_order_limit (fun m => (d m)%:E) 0 ->
  exists s : nat -> nat, (forall m, (s m < s m.+1)%N) /\
    measure_almost_everywhere mu
      [set x | extended_order_limit (fun m => (e (s m) x)%:E) 0].
Proof.
move=> he0 hd hLim.
have [D [hCount hDense]] := @scalar_norm_separable R.
have hMeasE m : is_measure_measurable_function mu (F (e m)).
  exact: (@real_integrand_measurable_scalar_norm R X mu hm _ (hd m).1).
have hNM m := @separable_target_measurable_normed R X V N hN D mu hm _ hCount
  hDense (hMeasE m).
have hNM0 : is_measurable_normed_function mu (F (fun _ : X => 0)).
  exact: (@measurable_normed_total_constant R X V N hN mu hm 0).
have hConv : converges_in_measure mu N (fun m => F (e m)) (F (fun _ => 0)).
  move=> eps heps.
  pose q := real_power eps (1/(1+1))^-1.
  have hq : 0 < q := real_power_strictly_positive _ heps.
  have [j hj] := extended_finite_order_limit_error hLim hq.
  exists j=> i hi.
  apply: (@lp_norm_small_gauge R X V N hN mu hm 1 eps _ (lexx 1) heps).
  - exact: (@measurable_normed_function_subtract R X V N hN mu hm (F (e i))
      (F (fun _ => 0)) (hNM i) hNM0).1.
  have hM := (@measurable_normed_function_subtract R X V N hN mu hm (F (e i))
    (F (fun _ => 0)) (hNM i) hNM0).1.
  have hEq : measure_almost_equal mu
      (partial_vector_subtract (F (e i)) (F (fun _ => 0))) (F (e i)).
    apply: (@measure_almost_everywhere_mono R X mu hm _ _ _
      (measure_almost_everywhere_true hm))=> x _.
    exists (e i x); split; last by [].
    by apply/partial_vector_subtract_graph; exists (e i x), 0; rewrite subr0.
  rewrite (@measure_lp_norm_almost_equal R X V N hN mu hm 1 _ _ (lexx 1) hM
    (hMeasE i) hEq).
  change (total_scalar_lp_norm mu 1%:E (e i) < q%:E)%E.
  have hAbs : is_measure_integral mu (real_total_integrand (fun x => `|e i x|))
      (d i)%:E.
    have ee : (fun x => `|e i x|) = e i.
      by apply: funext=> x; rewrite ger0_norm.
    by rewrite ee.
  rewrite (@total_lone_norm_from_absolute_integral R X mu hm (e i) (d i)
    (hMeasE i) hAbs) lte_fin.
  have h := hj i hi; rewrite subr0 in h.
  exact: le_lt_trans (ler_norm _) h.
have [s [hs hPoint]] := @convergent_in_measure_almost_subsequence R X V N hN
  (@scalar_norm_metric_complete R) mu hm (fun m => F (e m))
  (F (fun _ => 0)) hNM hNM0 hConv.
exists s; split=> //.
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hPoint).
move=> x [w [z [hw [hz hW]]]].
have eW m : e (s m) x = w m := hw m.
have ez : (0 : R) = z := hz.
have hL := @norm_sequence_extended_order_limit R V N hN w z hW.
rewrite -ez normr0 in hL.
have eF : (fun m => (`|w m|)%:E) = (fun m => (e (s m) x)%:E).
  by apply: funext=> m; rewrite -eW ger0_norm.
by rewrite eF in hL.
Qed.
End AlmostSubsequence.

Section DominatedZeroLimit.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.

(** Source for [gt_7_5_dominated_zero_limit]: the proof of Lemma 7.5,
    p. 151: “by the dominated convergence theorem”. Measurable functions
    dominated by a fixed integrable function and tending to zero almost
    everywhere have integrals tending to zero; Federer 2.4.9. *)
Lemma gt_7_5_dominated_zero_limit (e : nat -> X -> R) (H : X -> R) (c : R) :
  is_measure_integral mu (real_total_integrand H) c%:E ->
  (forall m, is_measure_measurable_function mu (real_total_integrand (e m))) ->
  (forall m x, `|e m x| <= H x) ->
  measure_almost_everywhere mu
    [set x | extended_order_limit (fun m => (e m x)%:E) 0] ->
  exists d : nat -> R,
    (forall m, is_measure_integral mu (real_total_integrand (e m)) (d m)%:E) /\
    extended_order_limit (fun m => (d m)%:E) 0.
Proof.
move=> hH hMeas hBound hLim.
have hZero : is_measure_integral mu (real_total_integrand (fun _ : X => 0))
    0%:E.
  have h := real_total_integral_scale hm 0 hH.
  have e0 : (fun x : X => 0 * H x) = (fun _ : X => 0).
    by apply: funext=> x; rewrite mul0r.
  by rewrite e0 mul0r in h.
have hDom m : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (e m)))
    (real_total_integrand H)).
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=> x _.
  exists (`|e m x|)%:E, (H x)%:E; split.
  - exists (e m x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first exact/real_total_integrand_graph.
    by rewrite lee_fin; exact: hBound.
have hConv : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun m => real_total_integrand (e m)) (real_total_integrand (fun _ => 0))).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hLim)=> x hx.
  exists (fun m => (e m x)%:E), 0%:E; split.
  - by move=> m; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  exact: hx.
have [a [err [b [ha [hb [_ [_ hab]]]]]]] := @measure_bounded_convergence R X
  mu hm (fun m => real_total_integrand (e m))
  (real_total_integrand (fun _ => 0))
  (real_total_integrand H) (ex_intro _ c hH) hMeas hZero.1 hDom hConv.
have eb : b = 0 := EFin_inj (measure_integral_unique hb hZero).
by exists a; split=> //; move: hab; rewrite eb.
Qed.
End DominatedZeroLimit.

Section FiniteZeroLimits.
Variable R : realType.

(** Source for [gt_7_5_zero_limit_sum]: the proof of Lemma 7.5, p. 151,
    applied to finitely many coordinates. A finite sum of real sequences
    tending to zero tends to zero. *)
Lemma gt_7_5_zero_limit_sum (I : Type) (s : seq I) (d : I -> nat -> R) :
  (forall j, extended_order_limit (fun m => (d j m)%:E) 0) ->
  extended_order_limit (fun m => (\sum_(j <- s) d j m)%:E) 0.
Proof.
move=> hd; elim: s=> [|j s ih].
  have e0 : (fun m : nat => (\sum_(j <- [::]) d j m)%:E) =
      (fun _ => (0 : R)%:E).
    by apply: funext=> m; rewrite big_nil.
  by rewrite e0; exact: real_constant_order_limit.
apply: real_error_extended_order_limit=> eps heps.
have heps2 : 0 < eps / 2 by rewrite divr_gt0.
have [N1 h1] := extended_finite_order_limit_error (hd j) heps2.
have [N2 h2] := extended_finite_order_limit_error ih heps2.
exists (maxn N1 N2)=> m hm.
have hm1 : (N1 <= m)%N := leq_trans (leq_maxl N1 N2) hm.
have hm2 : (N2 <= m)%N := leq_trans (leq_maxr N1 N2) hm.
have a1 := h1 m hm1; have a2 := h2 m hm2.
rewrite subr0 in a1; rewrite subr0 in a2.
rewrite big_cons subr0.
apply: le_lt_trans (ler_normD _ _) _.
by rewrite (splitr eps); exact: ltrD.
Qed.
End FiniteZeroLimits.
