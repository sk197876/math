(** Federer (1969), 4.1.1, p. 346, and 4.1.7, p. 356, as used
    in 5.2.14, p. 553: a scalar function which is continuous on an
    open subset U of R^m defines a distribution on U by integration
    against the original tests. The test functional is linear,
    satisfies the local order-zero bound of 4.1.1, p. 345, and the
    resulting distribution has the function as its density. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNorm HilbertFormCompactness
  RealNormUP NormMetric RealMetricBackground NormDifferentialUP
  NormDifferentialLocal NormBoundedLinearTopology NormClassOneUP NormRegularity
  NormRegularityLocal NormRegularityOperations NormRegularityBilinear
  SmoothCompactSet ContinuousMultilinearSealed Distributions
  SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP
  SmoothFunctionDerivativesUP SmoothFunctionSpaceUP SmoothFunctionSpaceLaws
  LinearSubspaceRepresentationUP ContinuousRealDual DistributionLocalBound
  RealIntegralLinearMapExistence NormCompactScalarSummability
  RealTotalCharacteristicBounds EllipticDistributionLimitUP
  EllipticScalarDensityLimit MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureSubsetIntegral RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic BorelRegularMeasureUP
  TopologicalBorel MeasureBasic NormCompactFunctionBound MeasureFiniteClosure
  OpenFamilyTopologyUP NormOpenTopology
  SmoothTestTopology SmoothFunctionTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ContinuousDensityDistribution.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation nu := (smooth_function_derivative_seminorm hD).

(** Source for [elliptic_test_product_class_zero]: Federer
    4.1.1, p. 346, the product of a continuous function on U with
    a test is continuous on the whole space, since it vanishes
    near every point outside the compact support. *)
Lemma elliptic_test_product_class_zero (h : X -> R^o) (p : DT)
    (K : smooth_compact_set GX U) :
  norm_class GX GS U h 0%N ->
  (forall x, ~ smooth_compact_carrier K x -> tv p x = 0) ->
  norm_class GX GS setT (fun x => h x * tv p x) 0%N.
Proof.
move=> hh hOff.
have hp := smooth_test_value_smooth hE p 0%N.
have hCls : norm_class GX GS U (fun x => h x * tv p x) 0%N :=
  @norm_class_scalar_product R X R^o NX NS GX GS U h (tv p) 0%N hh hp.
apply: norm_class_local_representatives=> x _.
case: (pselect (U x))=> hx.
- exists U, (fun x => h x * tv p x); split; first exact: hx.
  split; first by [].
  by split.
- pose V := (~` (smooth_compact_carrier K))%classic.
  have hO : @open XT V := closed_openC
    (compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact K)).
  have hInt y (hy : V y) : norm_domain_interior NX V y.
    apply: (norm_domain_interior_neighbourhood GX V y).2.
    by rewrite openE in hO; exact: hO y hy.
  exists V, (fun _ => (0 : R^o)); split.
  + by move=> hK; exact: hx (smooth_compact_in_domain K x hK).
  split; first by [].
  split; first exact: norm_class_constant hInt.
  by move=> y hy; rewrite hOff // mulr0.
Qed.

Variable h : X -> R^o.
Hypothesis hh : norm_class GX GS U h 0%N.
Local Notation F := (fun (p : DT) (x : X) => h x * tv p x).

(** Source for [elliptic_density_pairing_finite]: Federer 4.1.1,
    p. 346, each test pairing of the continuous density has a
    finite Lebesgue integral. *)
Lemma elliptic_density_pairing_finite (p : DT) :
  exists c : R, is_measure_integral mu (real_total_integrand (F p)) c%:E.
Proof.
have [K hK] := smooth_test_support_bound hE p.
have hOff x : ~ smooth_compact_carrier K x -> tv p x = 0.
  exact: (smooth_function_compact_support_iff hE K
    (smooth_test_inclusion hE p)).1 hK x.
have hWhole := elliptic_test_product_class_zero hh hOff.
pose C := @Build_smooth_compact_set R X NX GX setT (smooth_compact_carrier K)
  (fun _ _ => Logic.I) (smooth_compact_is_compact K).
have hZ x : ~ smooth_compact_carrier C x -> F p x = 0.
  by move=> hx; rewrite hOff // mulr0.
exact: (@norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m)
  C (F p) (norm_class_continuous hWhole) hZ).
Qed.

(** Source for [elliptic_density_pairing_linear]: Federer 4.1.1,
    p. 346, the integrand is linear in the test. *)
Lemma elliptic_density_pairing_linear c (p q : DT) x :
  F (c *: p + q) x = c * F p x + F q x.
Proof.
have hValues := congr1 (fun G : X -> R^o => G x)
  (hom_linear (smooth_test_values_hom hE) c p q).
change (tv (c *: p + q) x = c * tv p x + tv q x) in hValues.
by rewrite hValues mulrDr mulrCA.
Qed.

(** Source for [elliptic_continuous_density_distribution]:
    Federer 4.1.1, pp. 345–346, a function continuous on U is
    the density of a distribution on U. *)
Theorem elliptic_continuous_density_distribution :
  exists T : DD, @is_elliptic_scalar_distribution_density R m U hU T h.
Proof.
have [L hL] := @real_integral_linear_map_exists R X DT mu hm F
  elliptic_density_pairing_linear elliptic_density_pairing_finite.
have hCont : open_family_continuous
    (@smooth_test_opens R X R^o NX NS GX GS U E ev hE D hD)
    (norm_open_family GS) L.
  apply: (@distribution_continuity_local_bound R X R^o NX NS GX GS U hU
    E ev hE D hD L).2=> K.
  have hKc := smooth_compact_is_compact K.
  have [C [hC0 hC]] : exists C : R, 0 < C /\
      forall x, smooth_compact_carrier K x -> `|h x| <= C.
    exact: (@norm_class_zero_compact_bounded R X R^o NX NS GX GS U
      (smooth_compact_carrier K) h hKc (smooth_compact_in_domain K)
      (norm_class_continuous hh)).
  have hKm : measure_measurable mu (smooth_compact_carrier K).
    have hClosed := compact_closed (@metric_hausdorff R XT) hKc.
    have hCm := measure_measurable_complement
      (@euclidean_distribution_measure_open R m _ (closed_openC hClosed)).
    by rewrite setCK in hCm.
  have hKfin := @euclidean_distribution_measure_compact_finite R m
    (smooth_compact_carrier K) hKc.
  have hK0 := measure_nonnegative hm (smooth_compact_carrier K).
  pose mass := fine (mu (smooth_compact_carrier K)).
  have hMass : mu (smooth_compact_carrier K) = mass%:E.
    by rewrite /mass fineK // ge0_fin_numE.
  have hmass : 0 <= mass by rewrite -lee_fin -hMass.
  exists 0%N, (Num.bound (C * mass)).
  move=> f.
  pose g := smooth_test_step hE K f.
  pose nuf := nu K 0%N (smooth_fixed_test_inclusion hE K f).
  have hnu : 0 <= nuf := smooth_derivative_seminorm_nonnegative
    (smooth_function_derivative_seminorm_laws hD K 0%N) _.
  have hSupport := subspace_representation_member
    (smooth_fixed_test_space_laws hE K) f.
  have hOff x : ~ smooth_compact_carrier K x -> tv g x = 0.
    move=> hx; rewrite /tv /smooth_test_value /g smooth_test_step_evaluation.
    exact: (smooth_function_compact_support_iff hE K _).1 hSupport x hx.
  have hOn x : smooth_compact_carrier K x -> `|tv g x| <= nuf.
    move=> hx.
    have hBound := smooth_derivative_seminorm_bound
      (smooth_function_derivative_seminorm_laws hD K 0%N)
      (smooth_fixed_test_inclusion hE K f) (leqnn 0%N) hx.
    rewrite (@smooth_derivative_zero_norm R X R^o NX NS GX GS U E ev D hD
      _ x (smooth_compact_in_domain K x hx)) in hBound.
    by rewrite /tv /smooth_test_value /g smooth_test_step_evaluation.
  have hI := hL g.
  have hFx x : smooth_compact_carrier K x -> `|F g x| <= C * nuf.
    move=> hx; rewrite normrM.
    exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hC x hx) (hOn x hx).
  have hF0 x : ~ smooth_compact_carrier K x -> F g x = 0.
    by move=> hx; rewrite hOff // mulr0.
  have hUpper : `|L g| <= C * nuf * mass.
    have [hz|hpos] := eqVneq nuf 0.
      have hFz x : F g x = 0.
        case: (pselect (smooth_compact_carrier K x))=> hx; last exact: hF0.
        by apply/eqP; rewrite -normr_le0 -(mulr0 C) -hz; exact: hFx.
      have h0 := @real_total_integral_scale R X mu hm (F g) (L g) 0 hI.
      have hEq : (fun x => 0 * F g x) = F g.
        by apply: funext=> x; rewrite hFz mul0r.
      rewrite hEq mul0r in h0.
      have hL0 := measure_integral_unique hI h0.
      move: hL0=> [->]; rewrite normr0.
      by apply: mulr_ge0 => //; apply: mulr_ge0 => //; exact: ltW.
    have hc : 0 < C * nuf.
      by apply: mulr_gt0 => //; rewrite lt_def hpos hnu.
    have h1 := real_total_integral_supported_upper_bound hm hKm hc hI
      (fun x hx => le_trans (ler_norm _) (hFx x hx)) hF0.
    have hN := @real_total_integral_scale R X mu hm (F g) (L g) (-1) hI.
    have hN1 x : smooth_compact_carrier K x -> -1 * F g x <= C * nuf.
      move=> hx; rewrite mulN1r.
      have hn := ler_norm (- F g x); rewrite normrN in hn.
      exact: le_trans hn (hFx x hx).
    have hN0 x : ~ smooth_compact_carrier K x -> -1 * F g x = 0.
      by move=> hx; rewrite hF0 // mulr0.
    have h2 := real_total_integral_supported_upper_bound hm hKm hc hN
      hN1 hN0.
    rewrite hMass -EFinM lee_fin in h1.
    rewrite hMass -EFinM lee_fin mulN1r in h2.
    by rewrite ler_norml h1 andbT lerNl.
  have hCm : 0 <= C * mass := mulr_ge0 (ltW hC0) hmass.
  have hB := archi_boundP hCm.
  apply: (le_trans hUpper).
  rewrite mulrAC.
  have hMul := ler_wpM2r hnu (ltW hB).
  exact hMul.
have [T hT] := continuous_real_dual_represents
  (@distribution_test_topology_laws R X R^o NX NS GX GS U hU).1 hCont.
exists T=> p.
have hV x : ~ U x -> F p x = 0.
  move=> hx.
  have h0 := @smooth_test_value_outside R X R^o NX NS GX GS U E ev hE p x hx.
  by change (tv p x = 0) in h0; rewrite h0 mulr0.
have hTp : dv T p = L p.
  by rewrite /dv /distribution_value hT.
rewrite hTp.
exact: (@real_subset_integral_total R X mu U (F p) (F p) (L p)%:E
  (fun _ _ => erefl _) hV).2 (hL p).
Qed.
End ContinuousDensityDistribution.
