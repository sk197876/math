(** MK2, Lemma 7.6. Use the first estimate to choose the
    Lipschitz threshold, identify the area equation, and apply Lemma 6.31. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormDifferentialUP DifferenceQuotientBasics
  CurrentMapDifferential HoQualitative HoStepEstimate SymmetricForms EllipticSystemForms EuclideanHomOperator
  CoveringFamilyUP MetricClosedBalls MeasureUP MeasureRestriction MeasureSubsetIntegral
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction EuclideanDistributionMeasureContext
  RealSubsetIntegralAgreement FrozenTestIntegrals MeasureIntegralUP SummableRealFunctionUP HoStatement HoScaledNormLaws
  RealPower TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From MK2 Require Import VectorSobolevTrace EllipticOperators HomogeneousIntegrand.
From MK2 Require Import AreaRepresentativeStationarity AreaSchauderFinalEstimate AreaApproximationThreshold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationFromFirstEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation NO := (@euclidean_operator_norm R m k).
Local Notation TO := (real_norm_metric_space (@euclidean_operator_norm_is_norm R m k)).
Local Notation U r := (@metric_open_ball R T 0 r).
Local Notation C r := (@metric_closed_ball R T 0 r).
Local Notation hU r := (@ho_open_ball_interior R m (0:T) r).
Local Notation D := (@current_map_differential R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (U r)).
Local Notation l2 r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E (fun x : T => NH (f x))).
Local Notation W r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Tr r := (@mk2_6_16_vector_w1p_zero_trace R m k (U r) (hU r) 2).
Local Notation Act r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).
Local Notation Hnorm r u := (@ho_scaled_norm R T TH NH (D (U r) u) (C (r/4)) r (1/2)).
Local Notation Onorm r u := (@ho_scaled_norm R T TO NO (D (U r) u) (C (r/4)) r (1/2)).
Local Notation sol r g Fg u dG :=
  (norm_class_all_orders GX GY (U r) u /\
    W r g Fg /\ W r u (D (U r) u) /\
    Tr r (fun x => u x-g x) (fun x => D (U r) u x-Fg x) /\
    Act r dG (D (U r) u) 0 /\
    (forall (w : X -> Y) (Fw : X -> H), W r w Fw -> Act r dG Fw 0 ->
       l2 r (fun x => D (U r) u x-Fg x) <= (3 * l2 r (fun x => Fg x-Fw x))%R)).

Theorem mk2_7_6_approximation_from_first_estimate (G : H -> R^o) (dG dPhi : H -> Hom H R^o)
    (Hess : H -> S_m H R^o 2) (lam eta Gamma0 C0 : R) :
  (0 < m)%N -> 0 < lam -> lam < 1 -> 0 < eta <= 1 -> 0 < Gamma0 -> 1 <= C0 ->
  norm_class_all_orders GH GS setT G ->
  (forall z, has_norm_differential NH NS setT G z (dG z)) ->
  (forall s u0, exists L : Hom H R^o,
    has_norm_differential NH NS setT (fun t => dG t u0) s L /\
    forall v, L v = Hess s [tuple u0; v]) ->
  (forall s t, lam * NH t ^+ 2 <= elliptic_form_value (Hess s) t t <= lam^-1 * NH t ^+ 2) ->
  (forall z, NH z <= eta -> dG z=dPhi z) ->
  (forall r (g : X -> Y) lambda, 0 < r -> 0 <= lambda ->
    (forall x y, NY (g x-g y) <= lambda * NX (x-y)) ->
    exists (u : X -> Y) (Fg : X -> H), sol r g Fg u dG /\
      measure_almost_everywhere (mu r) [set x : T | has_norm_differential NX NY setT g x (Fg x)] /\
      (Hnorm r u <= ((Gamma0 * real_power r (-m%:R/2) * l2 r Fg)%R)%:E)%E /\
      (Onorm r u <= ((Gamma0 * real_power r (-m%:R/2) * l2 r Fg)%R)%:E)%E /\
      Gamma0 * real_power r (-m%:R/2) * l2 r Fg <= C0 * lambda) ->
  exists kappa : R, 0 < kappa <= eta /\
    exists Gamma : nat -> R, (forall j, 0 < Gamma j) /\
    forall r (g : X -> Y) lambda, 0 < r -> 0 <= lambda <= kappa ->
      (forall x y, NY (g x-g y) <= lambda * NX (x-y)) ->
      exists (u : X -> Y) (Fg : X -> H), sol r g Fg u dG /\
        measure_almost_everywhere (mu r) [set x : T | has_norm_differential NX NY setT g x (Fg x)] /\
        (forall theta, is_elliptic_system_test (U (r/4)) theta ->
          is_measure_subset_integral Leb (U (r/4))
            (real_total_integrand (fun x => dPhi (D (U (r/4)) u x) (D (U (r/4)) theta x))) 0%:E) /\
        (forall theta, is_elliptic_system_test (U (r/4)) theta ->
          is_measure_integral Leb
            (real_total_integrand (fun x => dPhi (D (U r) u x) (D setT theta x))) 0%:E) /\
        (Hnorm r u <= ((Gamma0 * real_power r (-m%:R/2) * l2 r Fg)%R)%:E)%E /\
        (Onorm r u <= ((Gamma0 * real_power r (-m%:R/2) * l2 r Fg)%R)%:E)%E /\
        forall n, (mk2_7_6_sixteenth_ball_sum u (0%R:T) r n <=
          (Gamma n * real_power r (-m%:R/2) * l2 r Fg)%:E)%E.
Proof.
move=> hm0 hlam hlam1 hEta hGamma0 hC hG hDG hHess hEll hSame hFirst.
have [eta0 [h0 [h01 hSchauder]]] := @mk2_6_31_schauder_estimate R m k G dG Hess lam hm0 hlam hlam1
  hG hDG hHess hEll.
have [kappa [hk hSmall]] := @mk2_7_6_approximation_threshold R eta eta0 C0 (andP hEta).1 h0 hC.
exists kappa; split; first exact hk.
have [A hA] := choice (fun n : nat => hSchauder (maxn 2 n) (leq_maxl 2 n)).
pose Gamma n := (4:R)^+n * (1+`|A n|) * Gamma0.
exists Gamma; split.
- move=> n.
  have hA0 : 0 < 1+`|A n| by apply: lt_le_trans ltr01 _; rewrite lerDl normr_ge0.
  have h4n : 0 < (4:R)^+n by rewrite exprn_gt0 ?ltr0n.
  exact (mulr_gt0 (mulr_gt0 h4n hA0) hGamma0).
move=> r g lambda hr /andP[hl0 hlk] hL.
have [u [Fg [hSol [hg [hNorm [hOp hBound]]]]]] := hFirst r g lambda hr hl0 hL.
pose rho := r/4.
pose U0 := U r.
pose V := U rho.
pose K := C rho.
have hRho : 0 < rho by rewrite /rho divr_gt0 ?ltr0n.
have hrho : rho < r by rewrite /rho ltr_pdivrMr ?ltr0n //; lra.
pose amount := Gamma0 * real_power r (-m%:R/2) * l2 r Fg.
have [he hη0] := hSmall lambda hlk.
have hV0 : V `<=` U0 by move=> x hx; exact: lt_trans hx hrho.
have hVK : V `<=` K by move=> x hx; exact: ltW hx.
have hP0 : (0:R) < 1/2 by rewrite divr_gt0 ?ltr0n.
have h0le : 0 <= rho := ltW hRho.
have hClass j : norm_class GX GY V u j := norm_class_open_restriction hV0 (hU rho) (hSol.1 j).
have eD x : V x -> D V u x=D U0 u x.
  move=> hx; exact: (@current_map_differential_open_subset R m k U0 V u x (hSol.1 1%N) hV0 (hU rho hx)).
have hAE : measure_almost_everywhere (mu rho) [set x : T | D V u x=D U0 u x].
  apply: (@measure_almost_everywhere_mono R T (mu rho) (hm rho) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb V)); exact eD.
have hVM : measure_measurable Leb V.
  exact: (@euclidean_distribution_measure_open R m V (@ho_open_ball_norm_open R m (0:T) rho)).
have hSta := @mk2_7_6_representative_stationarity R m k V U0 (hU rho) (hU r) hVM hV0 dG
  (D U0 u) (D V u) u hSol.2.2.2.2.1 (current_map_differential_class_one_field (hClass 1%N)) hAE.
have hPhi theta : is_elliptic_system_test V theta ->
    is_measure_subset_integral Leb V
      (real_total_integrand (fun x => dPhi (D V u x) (D V theta x))) 0%:E.
  move=> hTheta; apply: (real_subset_integral_agreement _ (hSta theta hTheta))=> x hx.
  have hPoint := @ho_scaled_norm_ge_value R T TH NH (D U0 u) K r (1/2) x (hVK x hx).
  have hN : NH (D V u x) <= eta.
    rewrite eD //; apply: le_trans _ (le_trans hBound he).
    by move: (le_trans hPoint hNorm); rewrite lee_fin.
  by rewrite (hSame _ hN).
have hPhiTotal theta : is_elliptic_system_test V theta ->
    is_measure_integral Leb (real_total_integrand (fun x => dPhi (D U0 u x) (D setT theta x))) 0%:E.
  move=> hTheta.
  have hZero x : dPhi (D U0 u x) 0 = 0 by rewrite -hom_as_linearE linear0.
  apply: (@elliptic_test_total_integral R m k V V theta (fun x z => dPhi (D U0 u x) z) 0%:E
    hTheta (fun _ hx => hx) (hU rho) hZero).1.
  apply: (real_subset_integral_agreement _ (hPhi theta hTheta))=> x hx.
  by rewrite eD.
exists u,Fg; split; first exact hSol.
split; first exact hg.
split; first exact hPhi.
split; first exact hPhiTotal.
split; first exact hNorm.
split; first exact hOp.
have hInit : (@ho_scaled_norm R T TH NH (D V u) V rho (1/2) <= amount%:E)%E.
  rewrite (@ho_scaled_norm_agree R T H _ hH NH (D V u) (D U0 u) V rho (1/2) eD).
  exact: (le_trans (@ho_scaled_norm_le R T TH NH (D U0 u) V K rho r (1/2) hVK h0le (ltW hrho) hP0) hNorm).
move=> n.
have hS := hA n u 0 rho amount hRho (le_trans hBound hη0) hClass hSta hInit.
rewrite (@mk2_6_31_original_ball_sumE R m k u (0:T) rho (maxn 2 n) hRho hClass) in hS.
apply: le_trans (@mk2_7_6_schauder_final_radius R m k u (0%R:T) r (maxn 2 n) n hr (leq_maxr 2 n) hSol.1) _.
have hFour : (0 <= ((4:R)^+n)%:E)%E by rewrite lee_fin exprn_ge0 ?ler0n.
apply: le_trans (lee_wpmul2l hFour hS) _.
rewrite -EFinM lee_fin /amount /Gamma.
have hN : 0 <= l2 r Fg := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm r) _) hSol.2.1.2.2.2.1.
have hA0 : A n <= 1+`|A n| by apply: le_trans (ler_norm _) _; rewrite lerDr ler01.
have hRewrite : (4:R)^+n * (A n * (Gamma0 * real_power r (-m%:R/2) * l2 r Fg)) =
  ((4:R)^+n * A n * Gamma0) * real_power r (-m%:R/2) * l2 r Fg by ring.
rewrite hRewrite.
have hAn := ler_wpM2l (exprn_ge0 n (ler0n R 4)) hA0.
exact (ler_wpM2r hN (ler_wpM2r (real_power_nonnegative _ _) (ler_wpM2r (ltW hGamma0) hAn))).
Qed.
End ApproximationFromFirstEstimate.
