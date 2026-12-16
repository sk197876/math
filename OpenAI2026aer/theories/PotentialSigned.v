(** OpenAI (2026), Lemma 2.4. Finite signed measures represented
    as differences of positive measures. *)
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
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial WeightedCancellation.
From OpenAI2026aer Require Import PotentialMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialSigned.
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

(** Source for [aer_signed_measure]: blueprint lt:potential.
    The two measures may be the Jordan parts. The estimates use
    only the sum of their masses. *)
Definition aer_signed_measure := (meas * meas)%type.
Variable v : aer_signed_measure.

(** Source for [aer_signed_mass]: blueprint eq:lt:gradient-equation.
    This is the total variation for the Jordan decomposition. *)
Definition aer_signed_mass := mass v.1 + mass v.2.

(** Source for [aer_act]: blueprint eq:lt:gradient-equation.
    Evaluate a signed measure on a summable function. *)
Definition aer_act (f : V -> R) := valm v.1 f - valm v.2 f.

(** Source for [aer_signed_mass_nonnegative]: blueprint
    eq:lt:gradient-equation. *)
Lemma aer_signed_mass_nonnegative : 0 <= aer_signed_mass.
Proof. exact (addr_ge0 (aer_mass_nonnegative _) (aer_mass_nonnegative _)). Qed.

(** Source for [aer_act_bound]: blueprint eq:lt:new-potential-bounds.
    Use the same uniform bound for both integrals. *)
Lemma aer_act_bound (f : V -> R) (c : R) :
  summ f -> (forall x, `|f x| <= c) -> `|aer_act f| <= c * aer_signed_mass.
Proof.
move=> fi dom; rewrite /aer_act /aer_signed_mass mulrDr.
apply: (le_trans (ler_normB _ _)).
exact (lerD (aer_measure_test_bound (fi _) dom) (aer_measure_test_bound (fi _) dom)).
Qed.

(** Source for [aer_act_scale]: blueprint eq:lt:gradient-equation.
    Scalar multiplication commutes with the pairing. *)
Lemma aer_act_scale (f : V -> R) c :
  summ f -> aer_act (fun x => c * f x) = c * aer_act f.
Proof.
move=> fi.
have eq (P : meas) := aer_integral_value_eq
  (@real_total_integral_scale R X _ (aer_measure_law P) _ _ c (fi P)).
by rewrite /aer_act !eq mulrBr.
Qed.

(** Source for [aer_act_negate]: blueprint eq:lt:gradient-equation.
    Account for the sign of a reflected derivative. *)
Lemma aer_act_negate (f : V -> R) :
  summ f -> aer_act (fun x => - f x) = - aer_act f.
Proof.
move=> fi; have eq := aer_act_scale (-1) fi.
by rewrite mulN1r in eq; rewrite -eq; congr aer_act; apply: funext=> x; rewrite mulN1r.
Qed.

(** Source for [aer_act_subtract]: blueprint eq:lt:gradient-equation.
    Pairing with a difference of two regularisations. *)
Lemma aer_act_subtract (f g : V -> R) :
  summ f -> summ g -> aer_act (fun x => f x - g x) = aer_act f - aer_act g.
Proof.
move=> fi gi.
have eq (P : meas) := aer_integral_value_eq
  (real_total_integral_subtract (aer_measure_law P) (fi P) (gi P)).
by rewrite /aer_act !eq; ring.
Qed.

(** Source for [aer_act_sum]: blueprint eq:lt:gradient-equation.
    Pairing with the trace of the differential. *)
Lemma aer_act_sum (I : finType) (f : I -> V -> R) :
  (forall i, summ (f i)) -> aer_act (fun x => \sum_i f i x) = \sum_i aer_act (f i).
Proof.
move=> fi.
have eq (P : meas) := aer_integral_value_eq
  (@cz_sum_integral R X _ (aer_measure_law P) I f (fun i => valm P (f i)) (fun i => fi i P)).
by rewrite /aer_act !eq sumrB.
Qed.

End PotentialSigned.
