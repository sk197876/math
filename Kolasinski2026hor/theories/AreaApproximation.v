(** MK2, Lemma 7.6. Smooth approximation with the modified
    area equation, the original area equation on the quarter ball,
    the Dirichlet comparison and the two derivative estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormRegularity NormDifferentialUP NormHigherDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanHomOperator EuclideanHomCompositionBound
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral MeasureIntegralUP
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality CurrentMapDifferential
  HoStatement HoQualitative EllipticSystemForms SymmetricForms CoveringFamilyUP MetricClosedBalls RealPower.
From GT2001 Require Import SobolevTraceGradientApproximation PotentialMorreyMollification.
From MK2 Require Import AreaIntegrand VectorSobolevTrace EllipticOperators
  DirichletSobolevCoordinateData AreaDirichletAlmostAgreement AreaSmoothRepresentative ComparisonLoneEstimate
  AreaWeakAffineSolution AreaDirichletGradientBound
  AreaDirichletAffineBound AreaFirstApproximationEstimate AreaScaledGradientMetric
  AreaSchauderFinalEstimate AreaApproximationFromFirstEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaApproximation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NO := (@euclidean_operator_norm R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation TO := (real_norm_metric_space (@euclidean_operator_norm_is_norm R m k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation U r := (@metric_open_ball R T 0 r).
Local Notation K r := (@metric_closed_ball R T 0 r).
Local Notation hU r := (@ho_open_ball_interior R m (0:T) r).
Local Notation B r := [set x : T | NX (x-(0:T)) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation D := (@current_map_differential R m k).
Local Notation Grad F := (fun x : T => NH (F x)).
Local Notation W0 V hV := (@mk2_6_2_vector_w1p R m k V hV 2).
Local Notation Tr0 V hV := (@mk2_6_16_vector_w1p_zero_trace R m k V hV 2).
Local Notation Act0 V hV := (@mk2_6_2_L_action R m k V hV V).
Local Notation Phi := (@mk2_7_2_area_integrand R m k).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation DN f j x z := (has_norm_higher_differential NH ev ZN setT f j x z).
Local Notation first E x := (continuous_multilinear_one_operator (hZ 1%N) (E 1%N x)).
Local Notation sol V hV g Fg u dG :=
  (norm_class_all_orders GX GY V u /\
    W0 V hV g Fg /\ W0 V hV u (D V u) /\
    Tr0 V hV (fun x => u x-g x) (fun x => D V u x-Fg x) /\
    Act0 V hV dG (D V u) 0 /\
    (forall (w : X -> Y) (Fw : X -> H), W0 V hV w Fw -> Act0 V hV dG Fw 0 ->
       N V (2:R) (Grad (fun x => D V u x-Fg x)) <= 3 * N V (2:R) (Grad (fun x => Fg x-Fw x)))).

Local Notation comparison_threshold :=
  (sval (cid (@mk2_6_14_lone_nonlinear_comparison R n k))).

Theorem mk2_7_6_smooth_area_approximation :
  exists (kappa epsilon Gamma0 : R) (G : H -> R) (Dphi Dg : forall j, H -> Z j) (Gamma : nat -> R),
    0 < kappa <= 1 /\
    0 < epsilon < Num.min (1/2) comparison_threshold /\
    0 < Gamma0 /\ (forall j, 0 < Gamma j) /\
    norm_class_all_orders GH GS setT G /\
    (forall j x, DN Phi j x (Dphi j x) /\ DN G j x (Dg j x)) /\
    (forall j x, NH x <= kappa -> Dphi j x=Dg j x) /\
    (forall x u, (1-epsilon) * (NH u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (Dg 2%N x)
        <= (1+epsilon) * (NH u)^+2) /\
    (exists C, 0 < C /\ forall x y, ZN 2%N (Dg 2%N x-Dg 2%N y) <= C * NH (x-y)) /\
    forall r (g : X -> Y) lambda, 0 < r -> 0 <= lambda <= kappa ->
      (forall x y, NY (g x-g y) <= lambda * NX (x-y)) ->
      exists (u : X -> Y) (Fg : X -> H),
        sol (U r) (hU r) g Fg u (fun z => first Dg z) /\
        measure_almost_everywhere (mu (U r)) [set x : T | has_norm_differential NX NY setT g x (Fg x)] /\
        (forall theta, is_elliptic_system_test (U (r/4)) theta ->
          is_measure_subset_integral Leb (U (r/4))
            (real_total_integrand (fun x => first Dphi (D (U (r/4)) u x) (D (U (r/4)) theta x))) 0%:E) /\
        (forall theta, is_elliptic_system_test (U (r/4)) theta ->
          is_measure_integral Leb (real_total_integrand (fun x => first Dphi (D (U r) u x) (D setT theta x))) 0%:E) /\
        (@ho_scaled_norm R T TH NH (D (U r) u) (K ((r/4)%R)) r (1/2) <=
          ((Gamma0 * real_power r (-(m%:R/2)) * N (U r) (2:R) (Grad Fg))%R)%:E)%E /\
        (@ho_scaled_norm R T TO NO (D (U r) u) (K ((r/4)%R)) r (1/2) <=
          ((Gamma0 * real_power r (-(m%:R/2)) * N (U r) (2:R) (Grad Fg))%R)%:E)%E /\
        forall j, (mk2_7_6_sixteenth_ball_sum u (0%R:T) r j <=
          ((Gamma j * real_power r (-(m%:R/2)) * N (U r) (2:R) (Grad Fg))%R)%:E)%E.
Proof.
have hmDim : (0 < m)%N by [].
have [_ [hComparison _]] := svalP (cid (@mk2_6_14_lone_nonlinear_comparison R n k)).
have [eps [eta [Ca [G [Dphi [Dg [Hess [Lip2 h]]]]]]]] :=
  @mk2_7_6_weak_area_affine_hessian R n k comparison_threshold (andP hComparison).1.
move: h=> [heps [hCa [heta [hG [hD [hEq [hBds [hLip [hKlip [hEll [hFirst [hPart [hDG0 hSol]]]]]]]]]]]]].
pose lam := 1-eps.
have he : 0 < eps := (andP heps).1.
have heHalf : eps < 1/2 by move: (andP heps).2; rewrite lt_min=> /andP[].
have hLam : 0 < lam by rewrite /lam; clear -heHalf; lra.
have hLam1 : lam < 1 by rewrite /lam; clear -he; lra.
pose omega := @euclidean_unit_ball_volume R m.
pose Caff := Ca * ((2:R)^+m * (2 * m%:R * k%:R)) * (4 * Num.sqrt omega).
have hCaff : 0 <= Caff by rewrite /Caff !mulr_ge0 ?exprn_ge0 ?ler0n ?sqrtr_ge0 ?ltW.
have [Gamma0 [C0 [hGamma0 [hC0 hEstimate]]]] :=
  @mk2_7_6_first_approximation_estimate R m k Caff hmDim hCaff.
pose dG z := first Dg z.
pose dPhi z := first Dphi z.
have eU r : U r=B r.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have eK r : K r=[set x : T | NX x <= r].
  by apply/seteqP; split=> x; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
have hMain r g lambda : 0 < r -> 0 <= lambda ->
    (forall x y, NY (g x-g y) <= lambda * NX (x-y)) ->
  exists (u : X -> Y) (Fg : X -> H),
    sol (U r) (hU r) g Fg u dG /\
    measure_almost_everywhere (mu (U r)) [set x : T | has_norm_differential NX NY setT g x (Fg x)] /\
    (@ho_scaled_norm R T TH NH (D (U r) u) (K ((r/4)%R)) r (1/2) <=
      ((Gamma0 * real_power r (-m%:R/2) * N (U r) (2:R) (Grad Fg))%R)%:E)%E /\
    (@ho_scaled_norm R T TO NO (D (U r) u) (K ((r/4)%R)) r (1/2) <=
      ((Gamma0 * real_power r (-m%:R/2) * N (U r) (2:R) (Grad Fg))%R)%:E)%E /\
    Gamma0 * real_power r (-m%:R/2) * N (U r) (2:R) (Grad Fg) <= C0 * lambda.
  move=> hr hLambda hL.
  move: (hU r).
  rewrite eU=> hV.
  have -> : hV=hB r by apply: Prop_irrelevance.
  have [u [F [Fg [W h]]]] := hSol r g lambda hr hLambda hL.
  move: h=> [hg [hu [hTr [hSta [hGa [hComp [hBorel [hFW [hu2 [hW2 [hWeak hAff]]]]]]]]]]].
  pose V := B r.
  have hM := @gt_ball_lebesgue_measurable R m (0:T) r.
  have hUU : measure_almost_everywhere (mu V) [set x : T | u x=u x].
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) setT _ _ (measure_almost_everywhere_true (hm V))).
    by move=> x _.
  have hUW := @mk2_7_6_sobolev_representative_agreement R m k V (hB r) 2 u u F W hUU hFW hu.
  have hStaW := @mk2_7_6_stationary_representative_agreement R m k V (hB r) dG F W 0 hM hFW hSta.
  have [v [hv [hvU hdW]]] := @mk2_7_6_smooth_solution_on_original_ball R m k (0:T) r u W G
    dG Hess lam hmDim hr hLam hG hFirst hPart hEll hStaW hu2 hW2 hWeak.
  pose d := D V v.
  have hUV : measure_almost_everywhere (mu V) [set x : T | u x=v x].
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hvU)=> x hx.
    exact (esym hx).
  have hWd : measure_almost_everywhere (mu V) [set x : T | W x=d x].
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hdW)=> x hx.
    exact (esym hx).
  have hFd : measure_almost_everywhere (mu V) [set x : T | F x=d x].
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _
      (@measure_almost_everywhere_and R T (mu V) (hm V) _ _ hFW hWd))=> x [h1 h2].
    exact (etrans h1 h2).
  have hvW := @mk2_7_6_sobolev_representative_agreement R m k V (hB r) 2 u v F d hUV hFd hu.
  have hEV : measure_almost_everywhere (mu V) [set x : T | u x-g x=v x-g x].
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hUV)=> x hx.
    by move: hx=> /= ->.
  have hED : measure_almost_everywhere (mu V) [set x : T | F x-Fg x=d x-Fg x].
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hFd)=> x hx.
    by move: hx=> /= ->.
  have hTrv := @mk2_7_6_trace_representative_agreement R m k V (hB r) 2
    (fun x => u x-g x) (fun x => v x-g x) (fun x => F x-Fg x) (fun x => d x-Fg x) hEV hED hTr.
  have hStav := @mk2_7_6_stationary_representative_agreement R m k V (hB r) dG F d 0 hM hFd hSta.
  have heD : N V (2:R) (Grad (fun x => F x-Fg x))=N V (2:R) (Grad (fun x => d x-Fg x)).
    rewrite /finite_total_scalar_lp_norm.
    apply: congr1; apply: (@total_scalar_lp_norm_almost_equal R T (mu V) (hm V) (2:R)%:E _ _
      hTr.1.2.2.2.1 hTrv.1.2.2.2.1).
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hED)=> x hx.
    by move: hx=> /= ->.
  have hCompv z Fz : W0 V (hB r) z Fz -> Act0 V (hB r) dG Fz 0 ->
      N V (2:R) (Grad (fun x => d x-Fg x)) <= 3 * N V (2:R) (Grad (fun x => Fg x-Fz x)).
    move=> hz hZ; rewrite -heD; exact: (hComp z Fz hz hZ).
  have hGrad := @mk2_7_6_dirichlet_gradient_factor_four R m k V (hB r) g v d Fg dG
    hDG0 hg hvW hTrv hCompv.
  have hNW : N V (2:R) (Grad W)=N V (2:R) (Grad d).
    rewrite /finite_total_scalar_lp_norm.
    apply: congr1; apply: (@total_scalar_lp_norm_almost_equal R T (mu V) (hm V) (2:R)%:E _ _
      hUW.2.2.2.1 hvW.2.2.2.1).
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hWd)=> x hx.
    by move: hx=> /= ->.
  have [w [hW hLen]] := @mk2_7_6_dirichlet_half_ball_hessian_bound R m k r Ca (2 * m%:R)
    u W Fg hmDim hr (ltW hCa) hu2 hW2 hUW.2.2.2.1 hg.2.2.2.1
    ltac:(by rewrite hNW) hAff.
  pose mass := omega * r^+m.
  have hm0 : 0 <= mass by rewrite /mass mulr_ge0 ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R m).2.
  have hmE : mu V setT=mass%:E.
    rewrite /measure_restrict setIT.
    have eV : V=[set x : T | `|x-(0:T)| < r] by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
    by rewrite eV euclidean_ball_measure.
  have [_ hdC] := @mk2_7_6_vector_sobolev_coordinate_data R m k V (hB r) hM mass v d hm0 hmE hvW.
  have hCap : measure_almost_everywhere (mu V) [set x : T | NH (Fg x) <= Num.sqrt m%:R * lambda].
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hGa)=> x hx; exact hx.2.
  have [hBound hEst] := hEstimate r v W Fg lambda w hr hLambda hv hdW
    (fun i j => (hW2 i j).1) hvW.2.2.2.1 hg.2.2.2.1 (fun i j => (hdC i j).1)
    hGrad hCap hW hLen.
  have eP : (-(m%:R/2):R) = -m%:R/2 by rewrite mulNr.
  exists v,Fg; split; first exact (conj hv (conj hg (conj hvW (conj hTrv (conj hStav hCompv))))).
  split.
  - apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hGa)=> x hx; exact hx.1.
  rewrite -eP eK.
  split.
  - rewrite (@mk2_7_6_scaled_gradient_hilbert_metric_agreement R m k d _ r (1/2)).
    exact: (hEst NH GH (fun z => lexx _)).
  split; last exact hBound.
  exact: (hEst NO (@euclidean_operator_norm_is_norm R m k) (@euclidean_operator_le_hilbert_norm R m k)).
have hSame z : NH z <= eta -> dG z=dPhi z by move=> hz; rewrite /dG /dPhi (hEq 1%N z hz).
have [kappa [hk [Gamma [hGamma hEnd]]]] := @mk2_7_6_approximation_from_first_estimate R m k G dG dPhi
  Hess lam eta Gamma0 C0 hmDim hLam hLam1 heta hGamma0 hC0 hG hFirst hPart hEll hSame hMain.
exists kappa,eps,Gamma0,G,Dphi,Dg,Gamma; split.
- apply/andP; split; first exact (andP hk).1.
  exact (le_trans (andP hk).2 (andP heta).2).
split; first exact heps.
split; first exact hGamma0.
split; first exact hGamma.
split; first exact hG.
split; first exact hD.
split.
- move=> j x hx; exact (hEq j x (le_trans hx (andP hk).2)).
split; first exact hBds.
split; first by exists Lip2.
move=> r g lambda hr hLambda hL.
have eP : (-(m%:R/2):R) = -m%:R/2 by rewrite mulNr.
rewrite eP.
exact: (hEnd r g lambda hr hLambda hL).
Qed.
End AreaApproximation.
