(** Grafakos (2014), Proposition 2.2.11(11) and Theorem
    2.2.14(3)–(4). The compactly supported smooth real inputs
    have summable Fourier components, by applying the coordinate
    derivative identity and an integrable product majorant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormMetric RealMetricBackground Hom EuclideanLebesgueDimensions
  HilbertFormCompactness EuclideanDistributionMeasureContext MetricClosedBalls EuclideanNormClosedBalls
  NormRegularity NormClassZeroTopology ScalarNormExtendedEmbedding NormCompactFunctionBound
  SmoothCompactSet NormCompactScalarSummability CoordinatePartials
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUP
  BorelFunctionUP BorelFunctionBasic BorelRegularMeasureUP SobolevTaylorMeasurability VectorDaniellPairingMeasurability
  CircularTrigonometrySealed.
From Grafakos2014 Require Import FourierDerivative FourierSummability GaussianNormalization.
From Grafakos2014 Require Import FourierCompactContinuity FourierCoordinateEnvelope FourierPolynomialBound
  FourierSmoothPartials FourierParseval.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierCompactSmooth.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation Tnorm := (real_norm_metric_space hN).
Local Notation M := (real_line_metric R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation TF := (@grafakos_fourier_real_function R n).
Local Notation tau := (2*@CircularTrigonometry.half_period R).
Local Notation W := (@grafakos_fourier_coordinate_envelope R).
Local Notation partials := (@coordinate_partials R n R^o NS).
Local Notation Smooth g := (norm_class_all_orders hN hS setT g).

Variable B : R.
Local Notation K := ([set x : Tnorm | N x <= B]).

Local Lemma compact_support_norm_ball : compact K.
Proof.
have h := @euclidean_norm_closed_ball_compact R n 0 B.
have e : metric_closed_ball (0:Tnorm) B = K.
  apply: funext=> x.
  change ((N (0-x) <= B) = (N x <= B) :> Prop).
  by rewrite sub0r inner_normN.
by rewrite e in h.
Qed.

Local Lemma compact_smooth_input (f : X -> R^o) :
  Smooth f -> (forall x, B < N x -> f x = 0) ->
  continuous (fun x : T => (f x : M)) /\
  (exists b : R, forall x, `|f x| <= b) /\ summable_real_functions Leb f.
Proof.
move=> hf hOff.
have h0 := (@norm_class_zeroP R X R^o N NS hN hS setT f).1 (hf 0%N).
have hNCont := @norm_class_zero_continuous_at R X R^o N NS hN hS setT f.
have hIso := @euclidean_distribution_inner_to_norm R n.
have hfCont : continuous (fun x : T => (f x : M)).
  move=> x.
  have h := continuous_comp (@hIso x) (hNCont x h0 I).
  exact: (continuous_comp h (@ScalarNormExtendedEmbedding.scalar_norm_real_identity_continuous R _)).
have hIncl : K `<=` setT by move=> x _.
have [b [hb hLocal]] :=
  @norm_class_zero_compact_bounded R X R^o N NS hN hS setT K f compact_support_norm_ball hIncl h0.
have hB x : `|f x| <= b.
  case: (leP (N x) B)=> hx; first exact: hLocal.
  by rewrite (hOff _ hx) normr0 ltW.
pose C := @Build_smooth_compact_set R X N hN setT K hIncl compact_support_norm_ball.
have hI : summable_real_functions Leb f.
  apply: (@norm_compact_scalar_summable R X N hN Leb hLeb
    (@euclidean_distribution_measure_borel R n) (@euclidean_distribution_measure_compact_finite R n) C f h0).
  move=> x hx; apply: hOff.
  rewrite ltNge; apply/negP=> h.
  exact: hx h.
split=> //; split=> //; by exists b.
Qed.

Theorem grafakos_2_2_11_compact_smooth_transform (f : X -> R^o) :
  0 <= B -> Smooth f -> (forall x, B < N x -> f x = 0) ->
  is_borel_function (fun x : T => ((TF f x).1 : M)) /\
  is_borel_function (fun x : T => ((TF f x).2 : M)) /\
  summable_real_functions Leb (fun x => (TF f x).1) /\
  summable_real_functions Leb (fun x => (TF f x).2).
Proof.
move=> hB hf hOff.
have [_ [_ hF]] := compact_smooth_input hf hOff.
have [a ha] := @summable_real_absolute R T Leb hLeb f hF.
have [hRe hIm] := @grafakos_2_2_11_compact_transform_borel R n f B a hB hOff hF ha.
pose d j := partials f (nseq n.*2 j).
have hD j : summable_real_functions Leb (d j).
  have hDs := @coordinate_partials_smooth R n R^o NS hS setT f (nseq n.*2 j) hf.
  have hDo := @grafakos_smooth_partials_zero_off_ball R n B f (nseq n.*2 j) hOff.
  exact: (compact_smooth_input hDs hDo).2.2.
have hdI j := @summable_real_absolute R T Leb hLeb (d j) (hD j).
have [b hb] := choice hdI.
pose C : R := `|a|+\sum_(j < n) `|b j|.
have hCa : a <= C.
  apply: le_trans (ler_norm a) _; rewrite lerDl.
  by apply: sumr_ge0=> j _; exact: normr_ge0.
have hCb j : b j <= C.
  have hs : `|b j| <= \sum_(l < n) `|b l|.
    rewrite (bigD1 j) //= lerDl.
    by apply: sumr_ge0=> l _; exact: normr_ge0.
  apply: le_trans (ler_norm (b j)) _.
  exact: (ler_wpDl (normr_ge0 a) hs).
have hMultipliers (x : X) (j : 'I_n) :
    ((tau*x j)^+2)^+n * `|(TF f x).1| <= C /\
    ((tau*x j)^+2)^+n * `|(TF f x).2| <= C.
  have hEq := @grafakos_2_2_11_even_partial_multiplier R n B f j x n hf hOff.
  have hAbs (v : R) : `|((-(tau*x j)^+2)^+n)*v| = ((tau*x j)^+2)^+n*`|v|.
    by rewrite normrM normrX normrN (ger0_norm (sqr_ge0 _)).
  have [_ [_ [h1 h2]]] := @grafakos_fourier_lone_integrable R n (d j) (b j) (hD j) (hb j) x.
  rewrite hEq /= !hAbs in h1 h2.
  exact: conj (le_trans h1 (hCb j)) (le_trans h2 (hCb j)).
have hDom (x : X) :
    `|(TF f x).1| <= ((2:R)^+2)^+n*C * \prod_(j < n) W (tau*x j) /\
    `|(TF f x).2| <= ((2:R)^+2)^+n*C * \prod_(j < n) W (tau*x j).
  have [_ [_ [h1 h2]]] := @grafakos_fourier_lone_integrable R n f a hF ha x.
  split.
  - exact: (@grafakos_fourier_polynomial_bound R n (fun j => tau*x j) _ C
      (normr_ge0 _) (le_trans h1 hCa) (fun j => (hMultipliers x j).1)).
  exact: (@grafakos_fourier_polynomial_bound R n (fun j => tau*x j) _ C
    (normr_ge0 _) (le_trans h2 hCa) (fun j => (hMultipliers x j).2)).
have hTau : 0 < tau by rewrite mulr_gt0 ?ltr0n ?grafakos_gaussian_half_period_positive.
have hW := @grafakos_fourier_product_envelope_integral R n tau hTau.
have hCW := @real_total_integral_scale R T Leb hLeb _ _ (((2:R)^+2)^+n*C) hW.
have hResult (u : T -> M) :
    is_borel_function u ->
    (forall x, `|u x| <= ((2:R)^+2)^+n*C * \prod_(j < n) W (tau*x j)) ->
    summable_real_functions Leb u.
  move=> hu hBound.
  have hMeas := @sobolev_borel_scalar_integrand_measurable R T Leb hLeb
    (borel_regular_borel_measurable hLeb (@euclidean_lebesgue_borel_regular R n)) u hu.
  have [s [hs _]] := @real_total_dominated_integral R T Leb hLeb _ _ _ hMeas hCW hBound.
  by exists s.
split=> //; split=> //.
exact: conj (hResult _ hRe (fun x => (hDom x).1)) (hResult _ hIm (fun x => (hDom x).2)).
Qed.

Theorem grafakos_2_2_14_compact_smooth_parseval (f g : X -> R^o) :
  0 <= B -> Smooth f -> Smooth g ->
  (forall x, B < N x -> f x = 0) -> (forall x, B < N x -> g x = 0) ->
  exists c : R, Int (fun x : X => f x*g x) c /\
    Int (fun x : X => (TF f x).1*(TF g x).1+(TF f x).2*(TF g x).2) c.
Proof.
move=> hB hf hg hOffF hOffG.
have [hfC [_ hfI]] := compact_smooth_input hf hOffF.
have [hgC [[b hb] hgI]] := compact_smooth_input hg hOffG.
have [hRe [hIm [hReI hImI]]] := grafakos_2_2_11_compact_smooth_transform hB hg hOffG.
exact: (@grafakos_2_2_14_real_parseval R n f g b (continuous_borel_function hfC)
  hfI hgC hb hgI hRe hIm hReI hImI).
Qed.
Theorem grafakos_2_2_14_compact_smooth_plancherel (f : X -> R^o) :
  0 <= B -> Smooth f -> (forall x, B < N x -> f x = 0) ->
  exists c : R, Int (fun x : X => (f x)^+2) c /\
    Int (fun x : X => (TF f x).1^+2+(TF f x).2^+2) c.
Proof.
move=> hB hf hOff.
have [hCont [[b hb] hI]] := compact_smooth_input hf hOff.
have [hRe [hIm [hReI hImI]]] := grafakos_2_2_11_compact_smooth_transform hB hf hOff.
exact: (@grafakos_2_2_14_real_plancherel R n f b hCont hb hI hRe hIm hReI hImI).
Qed.
End FourierCompactSmooth.
