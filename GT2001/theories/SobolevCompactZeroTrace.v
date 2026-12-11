(** Gilbarg and Trudinger (2001), §7.5, p. 154: “Theorem 7.4 shows that
    functions in W^{1,p}_loc(Omega) with compact support will in fact
    belong to W^{1,p}_0(Omega).” The statement is proved here for
    functions of W^{1,p}(Omega) on a domain of finite measure, with
    1 < p. The approximating tests are the regularisations of (7.13),
    which have compact support in Omega by Lemma 7.3, p. 150; their
    convergence in W^{1,p} is that of Lemma 7.2, p. 148, and (7.17),
    p. 150, on a neighbourhood of the support. Outside the support the
    weak derivatives vanish almost everywhere by Lemma 7.7, p. 152. The
    vector form applies the scalar statement to each coordinate, as in
    §7.5, p. 153. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormDifferentialLocal
  NormOpenDomainLaws NormClassOneUP NormClassOneRestriction
  NormClassHigherDerivative NormRegularity NormRegularityOperations
  NormHigherMultiPartialUP ContinuousMultilinearSealed FiniteCoordinates
  SymmetricMultiIndices SymmetricMonomialTuples Distributions
  DistributionIteratedDerivative SmoothCompactSet SmoothTestEvaluation
  SmoothTestRealisation SmoothCompactOpenTubeClosure MetricOpenThickening
  EuclideanDistributionMeasureContext MeasureUP MeasureBasic
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralUniqueness
  AdmissibleDeformationRectifiableRestriction MeasureLpAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality
  TotalScalarCutoff FunctionLatticeSeminormUP RealErrorOrderLimit
  ExtendedRealOrderLimit RealMetricBackground SmoothingKernelSealed
  SmoothingDilationSealed LocalUniquenessExample SummableRealFunctionUP
  NormBoundedLinearTopology InnerNormInequalities.
From GT2001 Require Import WeakDerivative SobolevSpaces
  SobolevTraceGradientApproximation SobolevFirstOrderTest
  SobolevClassicalDerivative MollificationFirstPartial SobolevCompactTestLp
  SobolevLocalIntegrability SobolevCoordinateFamilies
  SobolevFirstOrderCoordinateTrace LocalMollification
  MollificationLpRestriction MollificationSobolevInterior
  MollificationCompactSupport SobolevPositivePart SobolevVectorMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactZeroTrace.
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
Local Notation evm :=
  (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZNm :=
  (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation psi :=
  (@SmoothingDilation.value R n (@SmoothingKernel.value R n)).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX
  GS U hU E ev hE D hD).
Local Notation oi := (@gt_one_coordinate_multiindex n).
Local Notation diff j theta :=
  (tv (Q (symmetric_monomial_tuple ex (oi j)) theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation N p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Weak a f v := (@has_weak_derivative R n U hU 1%N a f v).
Local Notation V h := (@gt_7_3_interior_domain R n U h).
Local Notation SubInt f a :=
  (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Local Notation Lim z := (extended_order_limit (fun k => (z k)%:E) 0).

(** Source for [domain_measurable]: the open set Omega is Lebesgue
    measurable, Federer 4.1.1, p. 346, as in
    [euclidean_distribution_measure_open]. *)
Local Lemma domain_measurable : measure_measurable Leb (U : set T).
Proof.
have hOpen : @open XT U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX GX U x).1 (@hU x hx).
exact: (@euclidean_distribution_measure_open R n U hOpen).
Qed.

(** Source for [order_zero_index]: the multiindex of order zero,
    Gilbarg and Trudinger, §7.3, p. 149. *)
Local Definition order_zero_index : symmetric_indices n 0.
Proof.
refine (@Sub _ _ _ ([ffun _ : 'I_n => (ord0 : 'I_1)]) _).
have h : (\sum_(i < n) val ([ffun _ : 'I_n => (ord0 : 'I_1)] i))%N = 0%N.
  by apply: big1=> i _; rewrite ffunE.
by rewrite h.
Defined.

(** Source for [class_one_field_agreement]: the differential at a
    point depends only on the values on the open domain, Federer 3.1.1,
    p. 209, applied to two functions equal on the domain. *)
Local Lemma class_one_field_agreement (A : X -> Prop) (f g : X -> R^o)
    (P : X -> Hom X R^o) :
  (forall x, A x -> f x = g x) -> is_norm_class_one_field NX NS A f P ->
  is_norm_class_one_field NX NS A g P.
Proof.
move=> he hP; split.
- exact: (norm_class_zero_domain_agreement he (norm_class_one_zero hP)).
- move=> a ha.
  exact: (norm_differential_domain_agreement GX he
    (norm_class_one_differential hP ha)).
- exact: (norm_class_one_continuity hP).
Qed.

(** Source for [subset_norm_transfer]: a function equal almost
    everywhere on Omega to the extension by zero of a function in
    L^p(A), A a measurable subset of Omega, has the same L^p norm,
    Gilbarg and Trudinger, §7.1, p. 145. *)
Local Lemma subset_norm_transfer (A : set T) (p : R) (e f : X -> R) :
  1 <= p -> measure_measurable Leb A -> A `<=` U ->
  total_scalar_lp (measure_restrict Leb A) p%:E f ->
  measure_almost_everywhere mu [set x | e x = total_scalar_cutoff A f x] ->
  L p e /\ N p e = finite_total_scalar_lp_norm (measure_restrict Leb A) p%:E f.
Proof.
move=> hp hAM hAU hf hEq.
have eM : measure_restrict mu A = measure_restrict Leb A.
  apply: funext=> S; rewrite /measure_restrict setIA.
  have -> : (U : set T) `&` A = A.
    apply/seteqP; split=> x; first by case.
    by move=> hx; split; [exact: hAU|].
  by [].
have hAmu : measure_measurable mu A :=
  @measure_restrict_measurable R T Leb (U : set T) A hAM.
have hf' : total_scalar_lp (measure_restrict mu A) p%:E f by rewrite eM.
have [hc hcN] :=
  @gt_7_2_zero_extension_lp_isometry R T mu hMu p hp A hAmu f hf'.
rewrite eM in hcN.
have hEq' : measure_almost_equal mu
    (total_scalar_function (total_scalar_cutoff A f)) (total_scalar_function e).
  apply: (measure_almost_everywhere_mono hMu _ hEq)=> x hx.
  by exists (total_scalar_cutoff A f x); split.
have hE : L p e.
  apply: (@total_scalar_lp_finite_equivalence R T mu hMu p e).2.
  exact: (@measure_lp_function_almost_equal R T R^o NS GS mu hMu p _ _
    ((@total_scalar_lp_finite_equivalence R T mu hMu p _).1 hc) hEq').
split=> //.
rewrite -hcN /finite_total_scalar_lp_norm.
by rewrite (@total_scalar_lp_norm_almost_equal R T mu hMu p%:E e _ hE hc hEq).
Qed.

(** Source for [gt_7_5_compact_support_zero_trace]: §7.5, p. 154, the
    remark after the definition of W^{1,p}_0(Omega): a function of
    W^{1,p}(Omega) vanishing on Omega outside a compact subset K of
    Omega belongs to W^{1,p}_0(Omega). The approximating tests are the
    regularisations u_h of (7.13) with h below a margin of K in Omega
    (Lemma 7.3, p. 150), and their derivatives are the regularisations
    of the weak derivatives, (7.17), p. 150. *)
Theorem gt_7_5_compact_support_zero_trace (p mass : R) (K : set XT)
    (u : X -> R) (v : 'I_n -> X -> R) :
  1 < p -> 0 <= mass -> mu setT = mass%:E -> compact K -> K `<=` U ->
  (forall x, U x -> ~ K x -> u x = 0) -> L p u ->
  (forall j, Weak (oi j) u (v j) /\ L p (v j)) ->
  @in_zero_trace_sobolev_space R n U hU 1%N p u.
Proof.
move=> hp hMass hFin hK hKU hOff hu hv.
have hUM := domain_measurable.
have [r0 [hr0 hTube]] := @smooth_compact_open_tube_closure R X NX GX n ex
  (@coordinate_basisP R n) U hU
  (@Build_smooth_compact_set R X NX GX U K hKU hK).
pose C : set XT := @closure XT (@metric_open_thickening R XT K r0).
have [hCc hCU] : compact C /\ C `<=` U := hTube r0 hr0 (lexx r0).
have hNear k y : K k -> NX (k-y) < r0 -> C y.
  by move=> hk hky; apply: subset_closure; exists k.
pose A : set XT := @metric_open_thickening R XT K (r0/2).
have hAopen : @open XT A := @metric_open_thickening_open R XT K (r0/2).
have hAM : measure_measurable Leb (A : set T) :=
  @euclidean_distribution_measure_open R n A hAopen.
have hr02 : 0 < r0/2 by rewrite divr_gt0.
have hKA : K `<=` A.
  move=> k hk; exists k=> //.
  by change (NX (k-k) < r0/2); rewrite subrr inner_norm0.
have hAC : A `<=` C.
  move=> x [k hk hkx]; apply: (hNear k x hk).
  have hkx' : NX (k-x) < r0/2 := hkx.
  lra.
have hAU : A `<=` U := fun x hx => hCU x (hAC x hx).
pose r := r0/4.
have hr : 0 < r by rewrite /r divr_gt0.
have hAV : A `<=` V r.
  move=> x [k hk hkx]; exists (r0/3); split; first by rewrite /r; lra.
  move=> y hy; apply: hCU; apply: (hNear k y hk).
  have hkx' : NX (k-x) < r0/2 := hkx.
  have e : k-y = (k-x)+(x-y) by rewrite addrA subrK.
  rewrite e; apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  rewrite (real_seminorm_subtract GX.1 x y); lra.
have hFar h y : h < r0/2 -> ~ A y -> forall z, NX (z-y) <= h -> ~ K z.
  move=> hh hy z hz hzK; apply: hy; exists z=> //.
  change (NX (z-y) < r0/2); lra.
have hIn h y : h < r0/2 -> A y -> forall z, NX (z-y) <= h -> C z.
  move=> hh [k hk hky] z hz; apply: (hNear k z hk).
  have hky' : NX (k-y) < r0/2 := hky.
  have e : k-z = (k-y)+(y-z) by rewrite addrA subrK.
  rewrite e; apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  rewrite (real_seminorm_subtract GX.1 y z); lra.
have hVmono h x : h < r -> V r x -> V h x.
  by move=> hh [r' [hr' hB]]; exists r'; split=> //; exact: lt_trans hh hr'.
pose s k := r / (k.+2)%:R.
have hs k : 0 < s k by rewrite divr_gt0 // ltr0n.
have hsr k : s k < r.
  by rewrite /s ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hsr2 k : s k < r0/2.
  by apply: lt_trans (hsr k) _; rewrite /r; lra.
have hsLim eps : 0 < eps -> exists N0, forall k, (N0 <= k)%N -> s k < eps.
  move=> he.
  have hq : 0 <= r / eps by rewrite divr_ge0 // ltW.
  exists (Num.bound (r / eps))=> k hk.
  have hN := archi_boundP hq.
  have hk2 : ((Num.bound (r / eps))%:R <= (k.+2)%:R :> R).
    by rewrite ler_nat; apply: leq_trans hk _; rewrite leqW // leqnSn.
  have hlt : r / eps < (k.+2)%:R := lt_le_trans hN hk2.
  rewrite ltr_pdivrMr // in hlt.
  by rewrite /s ltr_pdivrMr ?ltr0n // mulrC.
have hLocU := @gt_7_22_lp_locally_integrable R n U p mass u hp hMass hFin hu.
have /choice [GQ hGQ] : forall k : nat,
    exists gq : (X -> R) * ('I_n -> X -> R),
    [/\ norm_class_all_orders GX GS setT gq.1,
      forall j y, has_norm_multi_partial NX evm ZNm setT gq.1 (oi j) y
        (gq.2 j y),
      forall y, A y -> SubInt (fun z => u z * psi (s k) (y-z)) (gq.1 y) /\
        forall j, SubInt (fun z => v j z * psi (s k) (y-z)) (gq.2 j y) &
      forall y, ~ A y -> gq.1 y = 0 /\ forall j, gq.2 j y = 0].
  move=> k.
  have [g [q [h1 h2 h3 h4]]] := @gt_7_3_compact_mollification_support R n U hU
    C K (s k) 1%N 'I_n oi u v (hs k) hCc hCU hOff hLocU (fun j => (hv j).1).
  exists (g, q); split=> //.
  - by move=> y hy; apply: h3; exact: hIn (hsr2 k) hy.
  - by move=> y hy; apply: h4; exact: hFar (hsr2 k) hy.
have hCS k : exists theta : DT, forall x, U x -> tv theta x = (GQ k).1 x.
  have [hg1 _ _ hg4] := hGQ k.
  have hSmU : norm_class_all_orders GX GS U (GQ k).1.
    move=> m.
    exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT U _ m
      (fun _ _ => Logic.I) hU (hg1 m)).
  have hOffC x : ~ smooth_compact_carrier
      (@Build_smooth_compact_set R X NX GX U C hCU hCc) x -> (GQ k).1 x = 0.
    by move=> hx; apply: (hg4 x _).1=> hA; exact: hx (hAC x hA).
  exact: (smooth_test_realisation hE hSmU hOffC).
have /choice [phi hphi] := hCS.
have /choice [P hP] : forall k, exists P : X -> Hom X R^o,
    is_norm_class_one_field NX NS setT (GQ k).1 P.
  move=> k; have [hg1 _ _ _] := hGQ k.
  exact: (@norm_class_firstP R X R^o NX NS GX GS setT (GQ k).1).1 (hg1 1%N).
have hPU k : is_norm_class_one_field NX NS U (tv (phi k)) (P k).
  apply: (@class_one_field_agreement U (GQ k).1).
    by move=> x hx; rewrite hphi.
  exact: (@norm_class_one_field_open_restriction R X R^o NX NS setT U _ _
    (fun _ _ => Logic.I) hU (hP k)).
pose w k j := diff j (phi k).
have hWk k j : Weak (oi j) (tv (phi k)) (w k j) /\ L p (w k j).
  have hLw : L p (w k j) := @gt_7_24_smooth_test_lp R n U hU _ p (ltW hp).
  split=> //.
  apply: (@gt_7_22_classical_first_weak_derivative_on R n U hU (tv (phi k))
    (P k) j (w k j) (hPU k)).
  - exact: (@gt_7_22_lp_locally_integrable R n U p mass _ hp hMass hFin
      (@gt_7_24_smooth_test_lp R n U hU (phi k) p (ltW hp))).
  - exact: (@gt_7_22_lp_locally_integrable R n U p mass _ hp hMass hFin hLw).
  move=> x hx.
  exact: (@gt_7_22_first_test_derivative R n U hU (phi k) j x (P k x) hx
    (norm_class_one_differential (hPU k) hx)).
have hWq k j x : U x -> w k j x = (GQ k).2 j x.
  move=> hx.
  rewrite /w (@gt_7_22_first_test_derivative R n U hU (phi k) j x (P k x) hx
    (norm_class_one_differential (hPU k) hx)).
  have [_ hg2 _ _] := hGQ k.
  exact: (@gt_7_3_first_partial_differential R n setT (GQ k).1 j x
    ((GQ k).2 j x) (P k x) (norm_class_one_differential (hP k) Logic.I)
    (hg2 j x)).
have hNonneg f : L p f -> 0 <= N p f.
  move=> hf.
  exact: (@function_seminorm_nonnegative _ _ _ _
    (finite_total_scalar_lp_norm_laws hMu p%:E) _ hf).
have hu0 := @gt_7_22_order_zero_of_lp R n U hU hUM p mass u order_zero_index
  hp hMass hFin hu.
have [g0 [q0 [hG0 hC0]]] := @gt_7_6_mollification_partial_converges R n 0 U
  hU hUM A p r hAM hr hAV order_zero_index u u hp hu hu hu0.
have hValue : Lim (fun k => N p (fun x => tv (phi k) x - u x)).
  apply: real_error_extended_order_limit=> eps heps.
  have [d [hd hD]] := hC0 eps heps.
  have [N0 hN0] := hsLim d hd.
  exists N0=> k hk.
  have [[hL0 hNe0] _] := hD (s k) (hs k) (hN0 k hk).
  have hAE : measure_almost_everywhere mu [set x | tv (phi k) x - u x =
      total_scalar_cutoff A (fun x => g0 (s k) x - u x) x].
    apply: (measure_almost_everywhere_mono hMu _
      (measure_restrict_almost_everywhere_set hLeb (U : set T)))=> x hx /=.
    have [_ _ hg3 hg4] := hGQ k.
    case: (pselect (A x))=> hA.
    - rewrite total_scalar_cutoff_on // hphi //; congr (_ - _).
      have [hI _] := hg3 x hA.
      have [_ hInt] := hG0 (s k) (hs k).
      have [hI0 _] := hInt x (hVmono (s k) x (hsr k) (hAV x hA)).
      exact: EFin_inj (measure_integral_unique hI hI0).
    have hux : u x = 0 := hOff x hx (fun hKx => hA (hKA x hKx)).
    by rewrite total_scalar_cutoff_off // hphi // (hg4 x hA).1 hux subrr.
  have [hLe hEq] := @subset_norm_transfer A p _ _ (ltW hp) hAM hAU hL0 hAE.
  by rewrite subr0 ger0_norm; [rewrite hEq | exact: hNonneg _ hLe].
have hGrad j : Lim (fun k => N p (fun x => w k j x - v j x)).
  have [gj [qj [hGj hCj]]] := @gt_7_6_mollification_partial_converges R n 1
    U hU hUM A p r hAM hr hAV (oi j) u (v j) hp hu (hv j).2 (hv j).1.
  have hZ := @gt_7_7_derivative_zero_level R n U hU u (v j) j 0 (hv j).1.
  apply: real_error_extended_order_limit=> eps heps.
  have [d [hd hD]] := hCj eps heps.
  have [N0 hN0] := hsLim d hd.
  exists N0=> k hk.
  have [_ [hL0 hNe0]] := hD (s k) (hs k) (hN0 k hk).
  have hAE : measure_almost_everywhere mu [set x | w k j x - v j x =
      total_scalar_cutoff A (fun x => qj (s k) x - v j x) x].
    apply: (measure_almost_everywhere_mono hMu _
      (measure_almost_everywhere_and hMu
        (measure_restrict_almost_everywhere_set hLeb (U : set T)) hZ)).
    move=> x [hx hz] /=.
    have [_ _ hg3 hg4] := hGQ k.
    case: (pselect (A x))=> hA.
    - rewrite total_scalar_cutoff_on // hWq //; congr (_ - _).
      have [_ hI] := hg3 x hA.
      have [_ hInt] := hGj (s k) (hs k).
      have [_ [hI0 _]] := hInt x (hVmono (s k) x (hsr k) (hAV x hA)).
      exact: EFin_inj (measure_integral_unique (hI j) hI0).
    have hux : u x = 0 := hOff x hx (fun hKx => hA (hKA x hKx)).
    rewrite total_scalar_cutoff_off // hWq // ((hg4 x hA).2 j) (hz hux).
    exact: subrr.
  have [hLe hEq] := @subset_norm_transfer A p _ _ (ltW hp) hAM hAU hL0 hAE.
  by rewrite subr0 ger0_norm; [rewrite hEq | exact: hNonneg _ hLe].
exact: (@gt_7_22_zero_trace_from_coordinate_approximations R n U hU hUM p mass
  u v phi w hp hMass hFin hu hv hWk hValue hGrad).
Qed.

(** Source for [gt_7_5_vector_compact_support_zero_trace]: §7.5,
    p. 154, applied to each coordinate of a map into R^k, §7.5, p. 153:
    a map of W^{1,p}(Omega, R^k) vanishing on Omega outside a compact
    subset of Omega belongs to W^{1,p}_0(Omega, R^k). *)
Theorem gt_7_5_vector_compact_support_zero_trace (k : nat) (p mass : R)
    (K : set XT) (u : X -> R_n R k) (Du : X -> Hom X (R_n R k)) :
  1 < p -> 0 <= mass -> mu setT = mass%:E -> compact K -> K `<=` U ->
  (forall x, U x -> ~ K x -> u x = 0) ->
  is_vector_sobolev_map hU p u Du -> is_vector_zero_trace_sobolev_map hU p u Du.
Proof.
move=> hp hMass hFin hK hKU hOff hS; split=> // j.
have [hW hL] := hS.
apply: (@gt_7_5_compact_support_zero_trace p mass K
  (vector_coordinate_function u j) (fun i => vector_weak_partial Du i j)
  hp hMass hFin hK hKU _ (hL j).1).
- move=> x hx hxK.
  by rewrite /vector_coordinate_function (hOff x hx hxK) ffunE.
- by move=> i; split; [exact: hW i j | exact: (hL j).2 i].
Qed.
End CompactZeroTrace.
