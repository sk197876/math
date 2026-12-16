(** Menne (2013), Theorem 3.2, p. 722. The a priori bound
    at finite p at least two on the unit ball. Move the coefficient
    difference to the represented divergence load, apply Giusti
    Theorem 10.15, and absorb the perturbation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric RealMetricBackground CoveringFamilyUP MetricClosedBalls
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticTestExtension
  NormOpenDomainLaws BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasureIntegralAlmostEquality MeasureIntegralUniqueness MeasureIntegralGraphEquivalence ExtendedPositivePower
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP EllipticL2
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  FiniteLpLowerLimitFiniteness ExtendedRealOrderLimit RealPower RadialHolderExtensionPolar.
From Giusti2003 Require Import StampacchiaClosedBallRestriction BoundaryDivergenceCoefficientFlux
  BoundaryFreezeDivergenceEquation BoundarySmoothTestMoments BoundarySupportedCoefficientPair.
From Giusti2003 Require Import DirichletDivergenceGradientEstimate.
From Menne2013 Require Import NearIdentityLoad NearIdentityLoadNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallNearIdentityEstimate.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | NX (x-(0:E)) < 1].
Local Notation nu := (measure_restrict Leb ball).
Local Notation hm := (measure_restrict_is_measure hLeb ball).
Local Notation Closed := (@metric_closed_ball R E (0:E) 1).
Local Notation Mu := (measure_restrict Leb Closed).
Local Notation M f := (is_measure_measurable_function nu (partial_function_total (f : E -> HT))).
Local Notation Int f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation D U f := (@current_map_differential R m k U f).
Local Notation Len f := (fun x : E => NH (f x)).
Local Notation Sq f := (fun x : E => (NH (f x))^+2).
Local Notation power f p := (fun x : E => real_power (NH (f x)) p).
Local Notation N p := (finite_total_scalar_lp_norm nu p%:E).
Local Notation L p := (total_scalar_lp nu p%:E).

Theorem menne_3_2_unit_ball_gradient_apriori p : 2 <= p ->
  exists eps C, 0 < eps <= 1/2 /\ 0 < C /\
  forall (A0 : A) (a : X -> A) (F g : X -> H) b (phi : nat -> X -> Y) (b_j : nat -> R),
    (forall v w, elliptic_form_value A0 v w=dot v w) ->
    (forall x, ball x -> (op (A0-a x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : E => (elliptic_form_value (a x) v w : RT))) ->
    M F -> Int (Sq F) b -> M g -> L p (Len F) -> L p (Len g) ->
    (forall theta, is_elliptic_system_test ball theta -> exists c : R,
      Int (fun x => elliptic_form_value (a x) (F x) (D ball theta x)) c /\
      Int (fun x => dot (g x) (D ball theta x)) c) ->
    (forall j, is_elliptic_system_test ball (phi j)) ->
    (forall j, M (fun x => D ball (phi j) x-F x) /\ Int (Sq (fun x => D ball (phi j) x-F x)) (b_j j)) ->
    extended_order_limit (fun j => (b_j j)%:E) 0 ->
    N p (Len F) <= C*N p (Len g).
Proof.
move=> hp.
have [K [hK hEst]] := @giusti_10_15_unit_ball_laplace_divergence_apriori R n k p hp.
pose K0 := real_power K p^-1.
have hK0 : 0 <= K0 := real_power_nonnegative _ _.
pose eps := (2*(K0+1))^-1.
have hDen : 0 < 2*(K0+1).
  rewrite mulr_gt0 ?ltr0n //; lra.
have he : 0 < eps by rewrite /eps invr_gt0.
have he2 : eps <= 1/2.
  rewrite /eps -(div1r (2*(K0+1))) ler_pdivrMr //.
  have e : 1/2*(2*(K0+1))=K0+1 by field; rewrite ?pnatr_eq0.
  rewrite e; lra.
have hSmall : K0*eps <= 1/2.
  change (K0/(2*(K0+1)) <= 1/2).
  rewrite ler_pdivrMr //.
  have e : 1/2*(2*(K0+1))=K0+1 by field; rewrite ?pnatr_eq0.
  rewrite e; lra.
exists eps,(2*(K0+1)); split; first by apply/andP; split.
split=> // A0 a F g b phi b_j hA0 hA hB hF hb hg hFp hgp hEq hTest hErr hLim.
pose G x := g x + @giusti_10_42_divergence_flux R m k (A0-a x) (F x).
have [hG [hGp hN]] := @menne_3_2_corrected_load_norm R n k ball p eps A0 a F g b
  (ltW he) hA hB hF hb hg hFp hgp.
have hDelta := @giusti_10_42_frozen_difference_borel R n k a A0 hB.
have hDiff theta : is_elliptic_system_test ball theta -> exists c : R,
    Int (fun x => elliptic_form_value (A0-a x) (F x) (D ball theta x)) c.
  move=> ht.
  have [_ [d [hD hd]]] := @giusti_10_3_smooth_test_quadratic_moments R m k ball theta ht.
  have hDer := @elliptic_test_restricted_gradient R m k ball theta ht.
  have hSupp x : D setT theta x <> 0 -> (op (A0-a x)%R <= eps%:E)%E.
    move=> hNe; apply: hA.
    case: (pselect (ball x))=> // hOff.
    by exfalso; exact: hNe (hDer.2 x hOff).
  have [c [hc _]] := @giusti_10_1_supported_coefficient_pair_integral R m k ball (fun x => A0-a x) hDelta
    F (D setT theta) eps b d (ltW he) hSupp hF hD hb hd.
  exists c; apply: (@measure_integral_almost_equal R E nu hm _ _ _ hc).
  apply: (@measure_almost_everywhere_mono R E nu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb ball))=> x hx.
  exists (elliptic_form_value (A0-a x) (F x) (D setT theta x))%:E.
  by rewrite !real_total_integrand_graph (hDer.1 x hx).
have hLap := @menne_3_2_laplace_equation_with_corrected_load R m k ball A0 a F g hA0 hEq hDiff.
have eB : ball = metric_open_ball (0:E) 1.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have eMu : Mu=nu by rewrite eB; exact: (@giusti_10_63_closed_ball_restricted_measure R m (0:E) 1 ltr01).
have hG0 : is_measure_measurable_function Mu (partial_function_total (G : E -> HN)).
  rewrite eMu.
  exact: (@elliptic_inner_norm_measurable R E nu H dot hH _ hm hG).
have hN0 (v : X -> H) (hv : L p (Len v)) : 0 <= N p (Len v).
  exact: (@function_seminorm_nonnegative R E (L p) (N p)
    (@finite_total_scalar_lp_norm_laws R E nu hm p%:E) _ hv).
have hPower (v : X -> H) (hv : L p (Len v)) : Int (power v p) (real_power (N p (Len v)) p).
  have h := @nonnegative_total_lp_power_integral R E nu hm p _ hv (fun x => inner_norm_nonnegative hH _).
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph /extended_positive_power.
have hGP : is_measure_integral Mu (real_total_integrand (power G p)) (real_power (N p (Len G)) p)%:E.
  by rewrite eMu; exact: hPower G hGp.
have [y [hy /andP[hy0 hyB]]] := @hEst G F (real_power (N p (Len G)) p) b phi b_j
  hG0 hGP hF hb hLap hTest hErr hLim.
have eY : y=real_power (N p (Len F)) p := EFin_inj (measure_integral_unique hy (hPower F hFp)).
have hp0 : 0 < p := lt_le_trans (ltr0n R 2) hp.
have hinv : 0 < p^-1 by rewrite invr_gt0.
have hRoot := @real_power_monotone R y _ p^-1 hy0 hyB hinv.
rewrite eY real_power_product ?hK ?real_power_nonnegative // in hRoot.
have hIter (v : X -> H) (hv : L p (Len v)) : real_power (real_power (N p (Len v)) p) p^-1 = N p (Len v).
  have hpN : p != 0 by rewrite gt_eqF.
  have e : p * p^-1 = 1 := mulfV hpN.
  by rewrite (@real_power_positive_iterate R _ p p^-1 (hN0 v hv) hp0 hinv) e (real_power_one_exponent (hN0 v hv)).
rewrite (hIter F hFp) (hIter G hGp) -/K0 in hRoot.
have hPert := le_trans hRoot (@ler_wpM2l R K0 hK0 _ _ hN).
have hE := @ler_wpM2r R _ (hN0 F hFp) _ _ hSmall.
have hAbs : N p (Len F) <= K0*N p (Len g) + (1/2)*N p (Len F).
  have e : K0*(N p (Len g)+eps*N p (Len F))=K0*N p (Len g)+(K0*eps)*N p (Len F) by ring.
  rewrite e in hPert; exact: le_trans hPert (lerD (lexx _) hE).
have h := hN0 g hgp.
lra.
Qed.
End UnitBallNearIdentityEstimate.
