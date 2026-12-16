(** Menne (2012), Lemma 7.8, p. 42.
    Choose a single smooth test with arbitrarily small errors in the map
    and its weak gradient and with the required gradient bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm HilbertFormCompactness RealNormUP NormMetric
  EuclideanOwnNormCompleteness EuclideanOwnNormSeparable CurrentMapDifferential NormRegularity
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureIntegralUP
  SummableRealFunctionUP MeasurableFunctionUP PartialFunctionBasic
  VectorLoneApproximation SmoothingConvolutionUP SmoothingKernelUP SmoothingDilationUP
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius SmoothingDilationIntegral
  EllipticSystemForms.
From Menne2012 Require Import AdjointContraction AdjointContractionGradient
  AdjointContractionLimit.
From Menne2012 Require Import AdjointBoundedGradientTests AdjointSmoothingContractionLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointTestApproximation.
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
Local Notation TY := (real_norm_metric_space GY).
Local Notation TH := (real_norm_metric_space GH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem menne_7_8_adjoint_test_approximation
    (a : X) (r M b d : R) (u : X -> Y) (Du : X -> H)
    (phi : X -> R) (family : R -> X -> R) :
  0 < r -> 0 <= M ->
  (forall z, r < NX (z-a) -> u z = 0) ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TY)) ->
  is_measure_measurable_function Leb (partial_function_total (Du : X -> TH)) ->
  Int (fun z => NY (u z)) b -> Int (fun z => NH (Du z)) d ->
  menne_adjoint_has_weak_gradient u Du ->
  measure_almost_everywhere Leb [set z | NH (Du z) <= M] ->
  is_vector_lone_approximable NY Leb
    (@menne_adjoint_compact_lipschitz_field R m Y NY GY a) u ->
  is_vector_lone_approximable NH Leb
    (@menne_adjoint_compact_lipschitz_field R m H NH GH a) Du ->
  is_smoothing_kernel phi -> is_smoothing_dilation phi family ->
  let U := [set z | NX (z-a) < r] in
  forall e : R, 0 < e -> exists (theta : X -> Y) (a0 a1 : R),
    is_elliptic_system_test U theta /\
    norm_class_all_orders GX GY setT theta /\
    Int (fun z => NY (theta z-u z)) a0 /\
    Int (fun z => NH (@current_map_differential R m k setT theta z-Du z)) a1 /\
    a0 < e /\ a1 < e /\
    forall z, U z -> NH (@current_map_differential R m k U theta z) <= M+e.
Proof.
move=> hr hM hOff hu hDu hb hd hWeak hBound hApprox hDApprox hPhi hFamily U e he.
have hComplete := @euclidean_own_norm_complete R k.
have hSep := @euclidean_own_norm_separable R k.
have [hHComplete hHSep] := @menne_adjoint_hom_space R m k.
have [deltaU [tauU [hDeltaU [hTauU hLimitU]]]] :=
  @menne_adjoint_smoothed_contraction_lone_limit R m Y NY GY
    a phi family u b hComplete hSep hu hb hPhi hFamily hApprox e he.
have [deltaD [tauD [hDeltaD [hTauD hLimitD]]]] :=
  @menne_adjoint_smoothed_contraction_lone_limit R m H NH GH
    a phi family Du d hHComplete hHSep hDu hd hPhi hFamily hDApprox e he.
have hM1 : 0 < M+1 by lra.
pose q := Num.min (1/4) (Num.min (deltaU/4) (Num.min (deltaD/4) (e/(4*(M+1))))).
have hq : 0 < q by rewrite /q !lt_min !divr_gt0 ?mulr_gt0 ?ltr0n ?ltr01.
have hq4 : q <= 1/4 by rewrite /q ge_min lexx.
have hqU : q <= deltaU/4 by rewrite /q !ge_min lexx !orbT.
have hqD : q <= deltaD/4 by rewrite /q !ge_min lexx !orbT.
have hqE : q <= e/(4*(M+1)) by rewrite /q !ge_min lexx !orbT.
pose s := 1-q.
have hsHalf : 1/2 < s by rewrite /s; lra.
have hs : 0 < s by lra.
have hs1 : s <= 1 by rewrite /s lerBlDr lerDl ltW.
have hsU : 1-deltaU < s <= 1 by rewrite hs1 andbT /s ltrD2l ltrN2; lra.
have hsD : 1-deltaD < s <= 1 by rewrite hs1 andbT /s ltrD2l ltrN2; lra.
have hInv0 : 0 <= s^-1-1 by rewrite subr_ge0 -div1r ler_pdivlMr // mul1r.
have hInv : s^-1-1 <= 2*q.
  rewrite -div1r lerBlDr ler_pdivrMr //.
  have hsHalfNonneg : 0 <= s-1/2 by rewrite subr_ge0; exact: ltW hsHalf.
  have h := mulr_ge0 (ltW hq) hsHalfNonneg.
  rewrite /s in h *; nra.
have hInvSmall : `|s^-1-1| < deltaD.
  rewrite (ger0_norm hInv0).
  apply: le_lt_trans hInv _.
  lra.
have hInvBound : s^-1*M <= M+e.
  have hE := hqE.
  rewrite ler_pdivlMr ?mulr_gt0 ?ltr0n // in hE.
  have h := @ler_wpM2r R M hM _ _ hInv.
  have hqm := mulr_ge0 (ltW hq) hM.
  nra.
have hMargin : 0 < r-s*r.
  rewrite subr_gt0 -[X in _ < X]mul1r ltr_pM2r // /s ltrBlDr ltrDl.
  exact: hq.
pose margin := Num.min tauU (Num.min tauD (r-s*r)).
have hPos : 0 < margin by rewrite /margin !lt_min hTauU hTauD hMargin.
pose eps := margin/2.
have heps : 0 < eps by rewrite /eps divr_gt0 ?ltr0n.
have hHalf : eps < margin by rewrite /eps ltr_pdivrMr ?ltr0n //; lra.
have heU : eps < tauU.
  apply: lt_le_trans hHalf _.
  by rewrite /margin ge_min lexx.
have heD : eps < tauD.
  apply: lt_le_trans hHalf _.
  by rewrite /margin !ge_min lexx !orbT.
have hMarginB : margin <= r-s*r by rewrite /margin !ge_min lexx !orbT.
have heR : s*r+eps < r.
  have h := lt_le_trans hHalf hMarginB.
  lra.
have hW := @smoothing_dilation_smooth R m phi hPhi family hFamily eps heps.
have hWoff := @smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily eps heps.
have hWnn := @smoothing_dilation_nonnegative R m phi hPhi family hFamily eps heps.
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily eps heps.
have [theta [G [hConv [hDConv [eG [hTheta [hTest hGrad]]]]]]] :=
  @menne_adjoint_smoothed_contraction_data R m k a s r eps M b d u Du
    (family eps) hs heR hOff hu hDu hb hd hWeak hBound hW hWoff hWnn hMass.
have hOne : `|(1:R)-1| < deltaU by rewrite subrr normr0.
have hConv1 : is_smoothing_convolution GY (family eps)
    (fun z => 1*:u (@menne_adjoint_contraction_source R m a s z)) theta.
  have eU : (fun z => 1*:u (@menne_adjoint_contraction_source R m a s z)) =
      @menne_adjoint_contracted_field R m k a s u.
    by apply: funext=> z; rewrite scale1r.
  by rewrite eU.
have [v0 [h0 h0Small]] := hLimitU s 1 eps theta hs hsU hOne
  (introT andP (conj heps heU)) hConv1.
have [v1 [h1 h1Small]] := hLimitD s s^-1 eps G hs hsD hInvSmall
  (introT andP (conj heps heD)) hDConv.
exists theta,v0,v1; split=> //; split=> //; split=> //; split; first by rewrite eG.
split=> //; split=> // z hz.
exact: le_trans (hGrad z hz) hInvBound.
Qed.
End AdjointTestApproximation.
