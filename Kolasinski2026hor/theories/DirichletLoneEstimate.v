(** MK2, Lemma 6.11, pp. 18–19. The L1 estimate on an
    open ball in terms of the (-1,1) norm of the signed
    linear elliptic distribution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormTopologyAdapters InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  Distributions SmoothCompactSet EuclideanDistributionMeasureContext SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator EuclideanRankOneInner FiniteCoordinates
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  RealMetricBackground BorelFunctionUP TopologicalBorel BorelRegularMeasureUP SobolevTaylorMeasurability
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarMeasurability MetricClosedBalls CoveringFamilyUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace NegativeNorms EllipticOperators Ellipticity CoefficientPath EllipticVariableAction.
From MK2 Require Import DirichletUnitBallLone DirichletCoefficientRepresentative DirichletAffineVolumeTransport
  DirichletAffineLone DirichletAffineTrace DirichletAffineNegativeNorm.
From Federer Require Import SphereIntegralParametric.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletLoneEstimate.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation U a r := [set x : E | NX (x-a)<r].
Local Notation B := [set x : E | `|x|<1].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation DD W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation Neg W hW := (@mk2_6_6_negative_norm R m k W hW 0 +oo).
Local Notation act W hW := (@mk2_6_2_T_action R m k W hW setT).
Local Notation N W := (finite_total_scalar_lp_norm (mu W) 1%:E).
Local Notation Trace W hW u F := (@mk2_6_16_vector_w1p_zero_trace R m k W hW 1 u F).

Theorem mk2_6_11_lone_estimate_nondecreasing :
  exists (eps : R) (Gamma : R -> R), 0 < eps <= 1/2 /\
  (forall s t, s <= t -> Gamma s <= Gamma t) /\
  forall Lam, 0 <= Lam -> 0 < Gamma Lam /\
  forall (a : X) (r : R) (hU : forall x, U a r x -> norm_domain_interior NX (U a r) x)
    (Q : X -> A) u F (S : DD (U a r) hU) L,
    0 < r -> 0 <= L -> r*L <= Lam ->
    Trace (U a r) hU u F -> act (U a r) hU Q F S ->
    measure_almost_everywhere (mu (U a r)) [set x | (op (Q x-b0)%R <= eps%:E)%E] ->
    (forall x y, U a r x -> U a r y -> (op (Q x-Q y)%R <= (L*NX (x-y))%:E)%E) ->
    ((N (U a r) (fun x => NY (u x)))%:E <= (Gamma Lam*r)%:E * Neg (U a r) hU S)%E.
Proof.
have [eps [GammaOf [heps [hMono hGamma]]]] := @mk2_6_11_unit_ball_lone_estimate R n k.
exists eps, GammaOf; split=> //; split=> // Lam hLam.
have [hGamma0 hEst] := hGamma Lam hLam.
pose Gamma := GammaOf Lam.
split=> // a r hU Q u F S L hr hL hLam0 hu hAct hNear hLip.
change ((N (U a r) (fun x => NY (u x)))%:E <= (Gamma*r)%:E * Neg (U a r) hU S)%E.
pose c := (r^+m)^-1.
have hc : 0 < c by rewrite /c invr_gt0 exprn_gt0.
pose f := @mk2_6_11_ball_coordinate R m a r.
pose q x := Q (f x).
pose v x := u (f x).
pose G x := r*:F (f x).
have eB : B=U (0:E) 1 by apply/seteqP; split=> x; rewrite /= subr0 inner_norm_topologyE.
have hBO : open B.
  have e0 : B=metric_open_ball (0:E) 1.
    by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
  by rewrite e0; exact: metric_open_ball_open.
have hBM : measure_measurable Leb B by rewrite eB; exact: (@gt_ball_lebesgue_measurable R m (0:E) 1).
have hBN : @open (real_norm_metric_space GX) B.
  exact: (continuousP _).1 (@euclidean_distribution_norm_to_inner R m) B hBO.
have hB x : B x -> norm_domain_interior NX B x.
  rewrite eB; exact: (@gt_ball_norm_domain_interior R m (0:E) 1 x).
have hV x : B x <-> U a r (f x) := @mk2_6_11_ball_coordinate_membership R m a r hr x.
have hTrace := @mk2_6_11_ball_coordinate_zero_trace R m k a r hr hB hU u F hu.
have hNear0 := @mk2_6_11_ball_coordinate_almost_everywhere R m a r hr _ hNear.
have hLip0 x y : B x -> B y -> (op (q x-q y)%R <= (Lam*NX (x-y))%:E)%E.
  move=> hx hy.
  apply: le_trans (hLip (f x) (f y) ((hV x).1 hx) ((hV y).1 hy)) _.
  have e : f x-f y=r*:(x-y).
    rewrite /f /mk2_6_11_ball_coordinate scalerBr.
    by rewrite opprD addrACA subrr add0r.
  rewrite lee_fin e inner_normZ (ger0_norm (ltW hr)) mulrA [L*r]mulrC.
  exact: (@ler_wpM2r R (NX (x-y)) (inner_norm_nonnegative hX _) _ _ hLam0).
have he0 := ltW (andP heps).1.
have hHalf : (1 / 2 : R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have he1 : eps < 1 := le_lt_trans (andP heps).2 hHalf.
have hSmall := @mk2_6_11_pointwise_coefficient_smallness R m k B hBO q Lam eps hLam hLip0 hNear0.
have hBound x (hx : B x) := (@mk2_6_9_form_perturbation R m k (q x) eps he0 he1 (hSmall x hx)).2.
pose M := 1+eps.
have hM : 0 <= M := addr_ge0 ler01 he0.
have [q0 [hOn hBorel]] := @mk2_6_11_borel_coefficient_path R m k B q Lam M hBN hLam hM hBound hLip0.
have eOne x : @mk2_6_11_path_coefficient R m k q0 1 x=q0 x.
  by rewrite /mk2_6_11_path_coefficient scale1r addrCA subrr addr0.
have hBorel0 s t : is_borel_function (fun x : E => (elliptic_form_value (q0 x) s t : RT)).
  have e : (fun x : E => (elliptic_form_value (q0 x) s t : RT)) =
      (fun x : E => (elliptic_form_value (@mk2_6_11_path_coefficient R m k q0 1 x) s t : RT)).
    by apply: funext=> x; rewrite eOne.
  rewrite e; exact: hBorel.
have hQ0 x : B x -> (op (q0 x) <= M%:E)%E.
  move=> hx; rewrite (hOn x hx); exact: (hBound x hx).
have hGM := hTrace.1.2.1.
have hGL := hTrace.1.2.2.2.1.
have hBM0 : measure_measurable Leb (setT `&` B) by rewrite setTI.
have hGM0 : is_measure_measurable_function (mu (setT `&` B)) (partial_function_total (G : E -> HT)) by rewrite setTI.
have hGL0 : total_scalar_lp (mu (setT `&` B)) 1%:E (fun x => NH (G x)) by rewrite setTI.
have hMeasC s t : is_measure_measurable_function (mu (setT `&` B)) (total_scalar_function
    (fun x => elliptic_form_value (q0 x) s t)).
  apply: (@real_total_scalar_measurable R E _ (hm (setT `&` B))).
  apply: (@sobolev_borel_total_measurable R E RT _ (hm (setT `&` B)))=> [W hW|]; last exact: hBorel0.
  apply: measure_restrict_measurable.
  exact: (@borel_regular_borel_measurable R E Leb hLeb (@euclidean_lebesgue_borel_regular R m) W hW).
pose e (i : 'I_m * 'I_k) := @euclidean_rank_one_hom R m k (@coordinate_basis R m i.1) (@coordinate_basis R k i.2).
have hL0 (C : smooth_compact_set GX B) :
    exists K : R, forall x (i j : 'I_m * 'I_k), smooth_compact_carrier C x ->
      `|elliptic_form_value (q0 x) (e i) (e j)| <= K.
  exists M=> x i j hx.
  have hX0 : B x := smooth_compact_in_domain C x hx.
  have h := @elliptic_form_value_bound R H NH GH (q0 x) M (hQ0 x hX0) (e i) (e j).
  have hNormE ij : NH (e ij) = 1.
    by rewrite /e rank_one_norm !coordinate_basis_inner_norm mulr1.
  by move: h; rewrite !hNormE !mulr1.
have [S0 hS0] := @mk2_6_2_T_exists_of_locally_bounded_coefficients R m k B hB setT q0 G
  hBM0 hGM0 hGL0 (fun i j => hMeasC (e i) (e j)) hL0.
have hAct0 : act B hB q G S0.
  apply: (@mk2_6_3_T_common_domain R m k B hB setT setT q0 q G G S0 erefl _ hS0)=> x [_ hx].
  by rewrite (hOn x hx).
have hU1 := hEst hB q v G S0 hTrace hAct0 hNear0 hLip0.
have hNorm := (@mk2_6_11_lone_ball_coordinate R m a r hr _ hu.1.2.2.1).2.
case: (eqVneq (Neg (U a r) hU S) (+oo)%E)=> hNegInf.
- have hGammaE : (0 < (Gamma*r)%:E)%E by rewrite lte_fin mulr_gt0.
  by rewrite hNegInf (gt0_muley hGammaE) leey.
have hNeg0 := @mk2_6_6_negative_norm_nonnegative R m k (U a r) hU 0 +oo S (leey _).
have hNegFin : Neg (U a r) hU S \is a fin_num.
  rewrite fin_numElt; apply/andP; split.
  - exact: lt_le_trans (ltNyr (0:R)) hNeg0.
  by rewrite lt_neqAle hNegInf leey.
pose b := fine (Neg (U a r) hU S).
have eNeg : Neg (U a r) hU S=b%:E := esym (fineK hNegFin).
have hT := @mk2_6_11_negative_norm_ball_transport R m k a r hr hB hU Q F b S S0 hAct hAct0
  ltac:(by rewrite eNeg).
have hN0 := @mk2_6_6_negative_norm_nonnegative R m k B hB 0 +oo S0 (leey _).
have hMul : (Gamma%:E * Neg B hB S0 <= Gamma%:E * (r*c*b)%:E)%E.
  have hGammaE : (0 <= Gamma%:E)%E by rewrite lee_fin; exact: ltW hGamma0.
  exact: (@lee_pmul R _ _ _ _ hGammaE hN0 (lexx _) hT).
have h := le_trans hU1 hMul.
rewrite /v hNorm -/c -EFinM lee_fin in h.
rewrite eNeg -EFinM lee_fin.
rewrite -(@ler_pM2l R c hc).
have e0 : c*(Gamma*r*b)=Gamma*(r*c*b) by ring.
by rewrite e0.
Qed.

Theorem mk2_6_11_lone_estimate :
  exists eps, 0 < eps <= 1/2 /\
  forall Lam, 0 <= Lam -> exists Gamma, 0 < Gamma /\
  forall (a : X) (r : R) (hU : forall x, U a r x -> norm_domain_interior NX (U a r) x)
    (Q : X -> A) u F (S : DD (U a r) hU) L,
    0 < r -> 0 <= L -> r*L <= Lam ->
    Trace (U a r) hU u F -> act (U a r) hU Q F S ->
    measure_almost_everywhere (mu (U a r)) [set x | (op (Q x-b0)%R <= eps%:E)%E] ->
    (forall x y, U a r x -> U a r y -> (op (Q x-Q y)%R <= (L*NX (x-y))%:E)%E) ->
    ((N (U a r) (fun x => NY (u x)))%:E <= (Gamma*r)%:E * Neg (U a r) hU S)%E.
Proof.
have [eps [Gamma [heps [_ hGamma]]]] := mk2_6_11_lone_estimate_nondecreasing.
exists eps; split=> // Lam hLam.
exists (Gamma Lam); exact: (hGamma Lam hLam).
Qed.
End DirichletLoneEstimate.
