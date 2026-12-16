(** Menne (2012), Lemma 7.8, p. 42.
    Approximate bounded dual fields by compact smooth tests
    without increasing their value bound. *)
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
From Federer Require Import NormedSmoothingSubstitution UnitKernelVectorAlmostBound
  MeasureAlmostUP MeasureAlmostBasic.
From Menne2012 Require Import AdjointContractionSmoothing AdjointLoneDensity.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointBoundedValueApproximation.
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

Theorem menne_7_8_bounded_value_test_approximants
    (a : X) (r M b : R) (u : X -> Y) (phi : X -> R) (family : R -> X -> R) :
  0 < r -> 0 <= M ->
  (forall z, r < NX (z-a) -> u z=0) -> (forall z, NY (u z) <= M) ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TY)) ->
  Int (fun z => NY (u z)) b ->
  is_smoothing_kernel phi -> is_smoothing_dilation phi family ->
  let U := [set z | NX (z-a) < r] in
  forall e : R, 0 < e -> exists (theta : X -> Y) (c : R),
    is_elliptic_system_test U theta /\
    Int (fun z => NY (theta z-u z)) c /\ c < e /\
    forall x, NY (theta x) <= M.
Proof.
move=> hr hM hOff hBnd hu hb hPhi hFamily U e he.
have hComplete := @euclidean_own_norm_complete R k.
have hSep := @euclidean_own_norm_separable R k.
have hApprox := @menne_7_8_compact_lipschitz_lone_dense R m Y NY GY a u b hComplete hSep hu hb.
have [delta [tau [hDelta [hTau hLimit]]]] :=
  @menne_adjoint_smoothed_contraction_lone_limit R m Y NY GY
    a phi family u b hComplete hSep hu hb hPhi hFamily hApprox e he.
pose q := Num.min (1/4) (delta/4).
have hq : 0 < q by rewrite /q lt_min !divr_gt0 ?ltr0n ?ltr01.
have hq4 : q <= 1/4 by rewrite /q ge_min lexx.
have hqD : q <= delta/4 by rewrite /q ge_min lexx orbT.
pose s := 1-q.
have hs : 0 < s by rewrite /s; lra.
have hs1 : s <= 1 by rewrite /s lerBlDr lerDl ltW.
have hsD : 1-delta < s <= 1 by rewrite hs1 andbT /s ltrD2l ltrN2; lra.
have hMargin : 0 < r-s*r.
  rewrite subr_gt0 -[X in _ < X]mul1r ltr_pM2r // /s ltrBlDr ltrDl.
  exact: hq.
pose margin := Num.min tau (r-s*r).
have hPos : 0 < margin by rewrite /margin lt_min hTau hMargin.
pose eps := margin/2.
have heps : 0 < eps by rewrite /eps divr_gt0 ?ltr0n.
have hHalf : eps < margin by rewrite /eps ltr_pdivrMr ?ltr0n //; lra.
have heT : eps < tau.
  apply: lt_le_trans hHalf _.
  by rewrite /margin ge_min lexx.
have hMarginB : margin <= r-s*r by rewrite /margin ge_min lexx orbT.
have heR : s*r+eps < r.
  have h := lt_le_trans hHalf hMarginB.
  lra.
have hW := @smoothing_dilation_smooth R m phi hPhi family hFamily eps heps.
have hWoff := @smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily eps heps.
have hWnn := @smoothing_dilation_nonnegative R m phi hPhi family hFamily eps heps.
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily eps heps.
pose uc := @menne_adjoint_contracted_field R m k a s u.
have [theta [hConv hTest]] := @menne_7_8_smoothed_contraction_exists R m k a s r eps u
    (family eps) b hs heR hOff hu hb hW hWoff.
have hOne : `|(1:R)-1| < delta by rewrite subrr normr0.
have hConv1 : is_smoothing_convolution GY (family eps)
    (fun z => 1*:u (@menne_adjoint_contraction_source R m a s z)) theta.
  have eU : (fun z => 1*:u (@menne_adjoint_contraction_source R m a s z)) = uc.
    by apply: funext=> z; rewrite scale1r.
  by rewrite eU.
have [c [hc hSmall]] := hLimit s 1 eps theta hs hsD hOne (introT andP (conj heps heT)) hConv1.
exists theta,c; split=> //; split=> //; split=> // x.
have hInt := @normed_smoothing_convolution_alternate_integral R m Y NY GY (family eps) uc theta hConv x.
apply: (@unit_weight_vector_almost_bound R X Y NY GY Leb (@euclidean_lebesgue_is_measure R m) (family eps)
  (fun z => uc (x-z)) (theta x) M hWnn hMass hInt).
apply: (@measure_almost_everywhere_mono R X Leb (@euclidean_lebesgue_is_measure R m) setT _ _
  (measure_almost_everywhere_true (@euclidean_lebesgue_is_measure R m)))=> z _ _.
exact: hBnd.
Qed.
End AdjointBoundedValueApproximation.
