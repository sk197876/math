(** OpenAI (2026), Lemma 2.4. Convergence of radial convolutions
    at points of finite closed ball derivate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import MeasureIntegralUniqueness StieltjesDistributionFunction
  BorelFunctionUP BorelFunctionBasic MeasureSplit.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial WeightedCancellation
  KernelDilation GradientDilation GradientTrace GradientSquare ConvolutionFubini.
From Federer Require Import MeasureDerivationContext DerivationExistence DerivationIntegral
  MeasureDerivates AbsoluteContinuousPart MeasureAlmostBasic MeasureAlmostUP
  MeasureSubsetIntegral CoveringFiniteLimitBounds CoveringRelationLimits
  NoncenteredBallRelations EuclideanNoncenteredVitali PartialFunctionUP
  ExtendedRealOrderTopology PartialFunctionBasic.
From Federer Require Import MetricDiameterUP MetricDiameter CenteredBallRelations
  EuclideanApproximateContext.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialBallRatio PotentialKernels PotentialGradient RadialApproximation
  RadialBallTests RadialError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialLimit.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Local Notation meas := (aer_finite_measure R m).
Local Notation mu := (@aer_measure_value R m).
Local Notation mass := (@aer_mass R m).
Local Notation valm P := (aer_integral_value (mu P)).
Local Notation summ := (fun f : V -> R => forall P : meas, integral (mu P) f (valm P f)).
Variable P : meas.
Local Notation nu := (mu P).
Local Notation mn := (aer_measure_law P).
Local Notation bn := (aer_measure_regular P).
Local Notation balls := (@centered_closed_ball_relation R X).
Local Notation D := (measure_derivate nu vol balls).
Local Notation good x b := (partial_function_graph D x b%:E).
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R) (eta : V -> R)
  (a Z : R).
Local Notation rho h := (cz_kernel_dilate h eta).
Hypothesis kernel : aer_potential_kernel G A eta a Z.
Local Notation nf := (aer_potential_field kernel).
Hypothesis radial : aer_radial_profile eta.

(** Source for [aer_radial_limit]: blueprint lt:potential.
    First approximate the profile. Then choose the tolerance for
    the mass ratios using the coefficients of this approximation.
    One choice of radius works for every smaller dilation. *)
Theorem aer_radial_limit (x : V) (b t : R) :
  (0 < m)%N -> good x b -> 0 <= b -> 0 < t ->
  exists d, 0 < d /\ forall h, 0 < h -> h < d ->
    `|valm P (fun y => rho h (x-y)) - b*a| < t.
Proof.
move=> mp db bn0 tp.
pose L0 := omega * 2^+m.
have lp : 0 < L0 := mulr_gt0 (euclidean_unit_ball_volumeE R m).2
  (exprn_gt0 m (ltr0n R 2)).
have ap : 0 < (2*b+3)*L0 by rewrite mulr_gt0 //; lra.
pose e0 := t / ((2*b+3)*L0).
have ep : 0 < e0 by rewrite /e0 divr_gt0.
have te : (2*b+3)*L0*e0 = t by rewrite /e0 mulrC divfK // gt_eqF.
have ce := norm_class_continuous (cz_smooth_trace nf 0%N).
have oe := cz_trace_supported nf.
have [n [r [c [radii approx]]]] := aer_radial_approximation mp ce oe radial ep.
pose Y := 1 + \sum_i `|c i|.
have yn : 0 <= \sum_i `|c i| by apply: sumr_ge0=> i _; exact: normr_ge0.
have yp : 0 < Y by apply: lt_le_trans (_ : 1 <= Y); rewrite /Y ?lerDl ?ltr01.
pose e1 := Num.min 1 (e0 / Y).
have e1p : 0 < e1 by rewrite /e1 lt_min ltr01 divr_gt0.
have e1b : e1 <= 1 by rewrite /e1 ge_min lexx.
have tol : Y * e1 <= e0.
  by rewrite mulrC -ler_pdivlMr //; rewrite /e1 ge_min lexx orbT.
have [d [dp near]] := aer_ball_error db e1p.
exists (Num.min 1 (d/2)); split.
- by rewrite lt_min ltr01 divr_gt0 // ltr0n.
move=> h hp; rewrite lt_min; move/andP=> [h1 hd].
have [sr orh _ ri] := cz_smoothing_density nf hp (ltW h1).
have ui := aer_translate_summable x sr orh P.
pose M z := fine (nu (B x (z*h))).
pose w z := omega * (z*h)^+m.
have scaled z : 0 < z <= 2 -> `|M z - b*w z| <= e1 * w z.
  move/andP=> [zp z2]; apply: near; first exact (mulr_gt0 zp hp).
  by apply: (le_lt_trans (ler_wpM2r (ltW hp) z2)); rewrite mulrC -ltr_pdivlMr // ltr0n.
have vs : w 2 = L0 * h^+m by rewrite /w /L0 exprMn mulrA.
have two : 0 < (2:R) <= 2 by rewrite lexx ltr0n.
have outer := scaled 2 two.
have left := @aer_ball_test_error R m _ r c eta e0 radii oe approx x h hp nu _ M
  mn bn (fun z _ => aer_mass_on P _) ui.
have right := @aer_ball_test_error R m _ r c eta e0 radii oe approx x h hp vol a w
  mv (euclidean_lebesgue_borel_regular R m)
  (fun z zp => euclidean_closed_ball_normalized_volume x (ltW (mulr_gt0 zp hp)))
  (cz_reflected_integral ri x).
have vn : 0 <= w 2 by rewrite vs; exact (ltW (mulr_gt0 lp (exprn_gt0 m hp))).
have each i : `|M (r i)-b*w (r i)| <= e1 * w 2.
  have [rp r2] := andP (radii i).
  apply: (le_trans (scaled _ (radii i))); apply: (ler_wpM2l (ltW e1p)).
  apply: (ler_wpM2l (ltW (euclidean_unit_ball_volumeE R m).2)).
  exact (lerXn2r m (ltW (mulr_gt0 rp hp)) (ltW (mulr_gt0 (ltr0n R 2) hp))
    (ler_wpM2r (ltW hp) r2)).
have middle := @aer_ball_sum_error R _ c (fun i => M (r i)) (fun i => w (r i))
  b e0 e1 (w 2) (ltW e1p) vn tol each.
rewrite vs in outer right middle.
exact (aer_smoothing_error (exprn_gt0 m hp) lp bn0 ep e1b te outer left middle right).
Qed.

End RadialLimit.
