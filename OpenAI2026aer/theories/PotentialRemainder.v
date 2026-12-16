(** OpenAI (2026), Lemma 2.4. The first order remainder after
    integrating a translated test against a signed measure. *)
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
From Federer Require Import NormFirstTaylorCompactRemainder NormCompactFunctionBound
  EuclideanCoordinateMetric EuclideanCoordinateTopology NormLinearDomainLaws
  ConvexLocalLipschitz LocalSlopeBound.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts WeightedCancellation.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialGradient
  PotentialTaylor PotentialProfile.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialRemainder.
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
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Variables (f : V -> R) (u : 'I_m -> V -> R) (s C : R).
Hypothesis test : aer_bounded_test f u s C.
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation eval P k x := (valm P (fun y => k (x-y))).

(** Source for [aer_pairing_remainder]: blueprint lt:potential.
    Integrate the uniform Taylor remainder with respect to a
    positive measure. *)
Lemma aer_pairing_remainder (t : R) :
  0 < t -> exists d, 0 < d /\ forall (P : meas) (x w : V), N w < d ->
    `|eval P f (x+w) - eval P f x - \sum_i w i * eval P (u i) x| <= t * N w * mass P.
Proof.
move=> tp.
have [r [rp rem]] := aer_test_remainder (aer_test_smooth test) (aer_test_supported test)
  (aer_partial_supported test) (aer_test_partial test) tp.
exists r; split=> // P x w small.
have fi y := aer_translate_summable y (aer_test_smooth test) (aer_test_supported test) P.
have ui i := aer_translate_summable x (aer_partial_smooth test i)
  (aer_partial_supported test i) P.
have sum := @cz_weighted_integral R X _ (aer_measure_law P) [the finType of 'I_m]
  (fun i y => u i (x-y)) (fun i => eval P (u i) x) ui w.
have inc := real_total_integral_subtract (aer_measure_law P) (fi (x+w)) (fi x).
apply: (aer_measure_test_bound (real_total_integral_subtract (aer_measure_law P) inc sum))=> y.
by rewrite [x+w-y]addrAC; exact (rem (x-y) w small).
Qed.

(** Source for [aer_signed_remainder]: blueprint lt:potential.
    Subtract the expansions and add the two error bounds. *)
Lemma aer_signed_remainder (t : R) :
  0 < t -> exists d, 0 < d /\ forall (v : signed) (x w : V), N w < d ->
    `|conv v f (x+w) - conv v f x - \sum_i w i * conv v (u i) x| <=
      t * N w * sizev v.
Proof.
move=> tp; have [d [dp rem]] := aer_pairing_remainder tp.
exists d; split=> // v x w small.
pose r (P : meas) := eval P f (x+w) - eval P f x - \sum_i w i * eval P (u i) x.
have eq : conv v f (x+w) - conv v f x - \sum_i w i * conv v (u i) x =
    r v.1 - r v.2.
  have sum : \sum_i w i * conv v (u i) x =
      (\sum_i w i * eval v.1 (u i) x) - \sum_i w i * eval v.2 (u i) x.
    by rewrite -sumrB; apply: eq_bigr=> i _; rewrite /aer_act mulrBr.
  have alg (aa bb cc dd ee ff : R) : aa-bb-(cc-dd)-(ee-ff) = aa-cc-ee-(bb-dd-ff) by ring.
  by rewrite sum /r /aer_act; exact (alg _ _ _ _ _ _).
rewrite eq /aer_signed_mass mulrDr.
exact (le_trans (ler_normB _ _) (lerD (rem v.1 x w small) (rem v.2 x w small))).
Qed.

End PotentialRemainder.
