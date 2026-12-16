(** Menne (2012), Lemma 7.8, p. 42.
    Mollification converges in L1 on the closure of compact Lipschitz fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormMetricSubtractContinuity
  NormRegularity NormClassZeroTotalMeasurable CompleteMetricUP
  EuclideanLebesgueDimensions EuclideanClosedBallGrowth EuclideanDistributionMeasureContext
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableNormedFunctionUP PartialFunctionBasic
  SummableRealFunctionUP TopologicalBorel
  VectorDaniellHypotheses VectorLoneApproximation SeparableTargetNormedMeasurability
  MeasurableTotalNormedArithmetic LocallyIntegrableVectorFieldUP
  SmoothingConvolutionUP SmoothingConvolutionArithmetic SmoothingKernelUP SmoothingDilationUP
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius SmoothingDilationIntegral
  CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness.
From Menne2012 Require Import AdjointContractionSmoothing AdjointContractionError
  AdjointContractionLimit.
From Menne2012 Require Import AdjointSmoothingLoneBound AdjointSmoothingError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothingLimit.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation TV := (real_norm_metric_space GV).
Local Notation Meas f := (is_measure_measurable_function Leb (partial_function_total (f : X -> TV))).

Theorem menne_adjoint_smoothing_lone_limit (a : X)
    (phi : X -> R) (family : R -> X -> R) (f : X -> V) (G : R -> X -> V) :
  is_complete_metric_space TV -> is_separable_normed_space GV ->
  is_locally_integrable_vector_field GX GV Leb f ->
  is_smoothing_kernel phi -> is_smoothing_dilation phi family ->
  is_vector_lone_approximable NV Leb
    (@menne_adjoint_compact_lipschitz_field R m V NV GV a) f ->
  (forall eps, 0 < eps -> is_smoothing_convolution GV (family eps) f (G eps)) ->
  forall e : R, 0 < e -> exists delta : R, 0 < delta /\
    forall eps, 0 < eps < delta ->
    exists d : R, Int (fun x => NV (G eps x-f x)) d /\ d < e.
Proof.
move=> hComplete hSep hField hPhi hFamily hApprox hG e he.
have [D [hCount hDense]] := hSep.
have hMeasNorm (v : X -> TV) : Meas v ->
    is_measurable_normed_function Leb (partial_function_total v).
  exact: (@separable_target_measurable_normed R X V NV GV D Leb hLeb
    (partial_function_total v) hCount hDense).
have hf := @locally_integrable_vector_measurable R X V NX NV GX GV Leb f hField.
have he4 : 0 < e/4 by rewrite divr_gt0 // ltr0n.
have [v [b [[hv [r [L [M [hr [hL [hM [hLip [hBound hOff]]]]]]]]] [hb hb4]]]] :=
  hApprox (e/4) he4.
have [bv [hVNorm _]] := @menne_adjoint_contraction_lipschitz_lone R m V NV GV
  a 1 0 r L M v (introT andP (conj ltr01 (lexx _))) hr hL hM hLip hBound hOff.
have hN : Int (fun z => NV (v z)) bv.
  apply: (measure_integral_graph_equivalent _ hVNorm)=> x z.
  by rewrite !real_total_integrand_graph scale0r sub0r (real_seminorm_negate GV.1).
have hVField := @menne_adjoint_lone_locally_integrable R m V NV GV v bv hv hN.
have hVneg := @measurable_normed_total_scale R X V NV GV Leb hLeb (-1) v (hMeasNorm _ hv).
have hFvNorm := @measurable_normed_total_add R X V NV GV Leb hLeb f (fun x => (-1)*:v x)
  (hMeasNorm _ hf) hVneg.
have eqDiff : (fun x => f x+(-1)*:v x) = (fun x => f x-v x).
  by apply: funext=> x; rewrite scaleN1r.
rewrite eqDiff in hFvNorm.
have hDField := @menne_adjoint_lone_locally_integrable R m V NV GV
  (fun x => f x-v x) b hFvNorm.1 hb.
pose C := L*((@euclidean_closed_unit_volume R m)*(r+1)^+m).
have hR1 : 0 < r+1 := addr_gt0 hr ltr01.
have hV0 := ltW (@euclidean_closed_unit_volume_laws R m).2.
have hC : 0 <= C := mulr_ge0 hL (mulr_ge0 hV0 (exprn_ge0 _ (ltW hR1))).
have hC1 : 0 < C+1 by lra.
pose delta := Num.min 1 ((e/2)/(C+1)).
have hdPos : 0 < delta by rewrite /delta lt_min ltr01 !divr_gt0 ?ltr0n.
exists delta; split=> // eps /andP [heps heNear].
have hDelta1 : delta <= 1 by rewrite /delta ge_min lexx.
have he1 : eps < 1 := lt_le_trans heNear hDelta1.
have heE : eps < (e/2)/(C+1).
  apply: lt_le_trans heNear _.
  by rewrite /delta ge_min lexx orbT.
have hW := @smoothing_dilation_smooth R m phi hPhi family hFamily eps heps.
have hWoff := @smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily eps heps.
have [Q hQ] := @compact_smooth_convolution_exists R m V NV GV hComplete hSep
  v hVField (family eps) hW eps hWoff.
have hDiff := @smoothing_convolution_subtract R m V NV GV
  (family eps) f v (G eps) Q (hG eps heps) hQ.
have hWnn := @smoothing_dilation_nonnegative R m phi hPhi family hFamily eps heps.
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily eps heps.
have [dv [hDv hDB]] := @menne_adjoint_smoothing_lone_bound R m V NV GV
  (family eps) (fun x => f x-v x) (fun x => G eps x-Q x) eps b
  hComplete hSep hDField hW hWoff hWnn hMass hb hDiff.
have [de [hDe hEB]] := @menne_adjoint_smoothing_lipschitz_lone R m V NV GV
  phi family v Q a r eps L hComplete hSep hVField hPhi hFamily
  hr heps hL hOff hLip hQ.
have hErrorSmall : de < e/2.
  have hRE : 0 <= r+eps := ltW (addr_gt0 hr heps).
  have hRE1 : r+eps <= r+1 by rewrite lerD2l ltW.
  have hPower := lerXn2r m hRE (ltW hR1) hRE1.
  have hB := @ler_wpM2l R (L*eps) (mulr_ge0 hL (ltW heps)) _ _
    (@ler_wpM2l R _ hV0 _ _ hPower).
  apply: le_lt_trans (le_trans hEB hB) _.
  rewrite mulrAC -/C.
  have h := heE.
  rewrite ltr_pdivlMr // mulrDr mulr1 in h.
  have hNonneg := ltW heps.
  lra.
have hGClass := @compact_smooth_convolution_smooth R m V NV GV hComplete hSep
  f hField (family eps) eps (G eps) hW hWoff (hG eps heps).
have hopen U : @open T U -> measure_measurable Leb U.
  by move=> h; exact: (@euclidean_distribution_measure_borel R m U (open_borel_set h)).
have hg := @norm_class_zero_total_measurable R X V NX NV GX GV Leb hLeb hopen (G eps)
  (norm_class_continuous (hGClass 0%N)).
have hOpp : Int (fun x => NV (v x-f x)) b.
  apply: (measure_integral_graph_equivalent _ hb)=> x z.
  by rewrite !real_total_integrand_graph (real_seminorm_subtract GV.1).
have [d1 [hd1 hd1B]] := @vector_norm_error_transfer_integral R X V NV GV Leb hLeb
  (G eps) Q v _ _ (hMeasNorm _ hg) (hMeasNorm _ hv) hDv hDe.
have [d2 [hd2 hd2B]] := @vector_norm_error_transfer_integral R X V NV GV Leb hLeb
  (G eps) v f _ _ (hMeasNorm _ hg) (hMeasNorm _ hf) hd1 hOpp.
exists d2; split=> //.
lra.
Qed.
End SmoothingLimit.
