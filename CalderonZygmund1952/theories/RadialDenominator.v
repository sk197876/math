(** OpenAI Lemma 2.4. Replace the square of the norm in the
    power profile by a smooth strictly positive function. *)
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
From Federer Require Import NormHigherCurveDerivativeUP
  ContinuousMultilinearSealed ScalarSmoothSequenceUP ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth.
From Federer Require Import NormDifferentialLinear NormDifferentialArithmetic
  ProductInnerDifferential InnerProductUP LaplacianRadialProfile LaplacianRadialPower
  RealPower RealPowerDifferential RealPowerSuccessor RealPowerLogarithm.
From CalderonZygmund1952 Require Import ProfileCutoff CompactPartial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialDenominator.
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
Local Notation ip := (@euclidean_inner_product R m).
Local Notation q := (fun x : V => ip x x).
Local Notation g := (@ScalarUnitCutoff.value R).
Local Notation laws := (@ScalarUnitCutoff.laws R).
Local Notation cls := (norm_class_all_orders hR hR (fun _ => True)).
Local Notation lin := (@scalar_coefficient_linear_map R R^o).
Local Notation dif := (@has_norm_differential R R^o R^o abs abs (fun _ => True)).
Local Notation inside := (@norm_domain_interior R V N (fun _ => True)).

(** Source for [cz_denominator]: OpenAI Lemma 2.4, regularisation
    of the Newtonian potential. The added term vanishes from
    the unit sphere onwards. *)
Definition cz_denominator (x : V) := q x + g (q x).
Local Notation T := cz_denominator.

(** Source for [cz_denominator_positive]: OpenAI Lemma 2.4.
    Only at the origin is a positive addition needed. *)
Lemma cz_denominator_positive x : 0 < T x.
Proof.
have nn : 0 <= q x by rewrite -(inner_norm_sqr hB) sqr_ge0.
rewrite /cz_denominator.
case: (ltP 0 (q x))=> [p|z].
- by have := (andP (scalar_unit_cutoff_bounds laws (q x))).1; lra.
by rewrite (scalar_unit_cutoff_lower laws z); lra.
Qed.

(** Source for [cz_profile_smooth]: OpenAI Lemma 2.4 and Federer
    5.2.10, p. 545. The positive denominator allows arbitrary
    real powers, including at the origin. *)
Lemma cz_profile_smooth (p : R) :
  smooth (fun x => real_power (T x) p).
Proof.
have op : forall x, True -> inside x.
  by move=> x _; exists 1; split=> //; exact: ltr01.
have sq := @radial_quadratic_smooth R m (fun _ => True) op.
have [d [sg _ _ _ _]] := cz_cutoff_derivative R.
move=> n.
have st := norm_class_add (sq n) (norm_class_compose_on (fun _ _ => I) (sq n) (sg n)).
have pp := radial_profile_scalar_smooth (power_profile_differential p) 0%N n.
have sp := norm_class_compose_on (fun x _ => cz_denominator_positive x) st pp.
apply: (norm_class_domain_agreement _ sp)=> x _.
by rewrite /power_profile /falling_power big_ord0 mul1r subr0.
Qed.

(** Source for [cz_profile_differential]: OpenAI Lemma 2.4
    and Federer 5.2.10, p. 545. Retain the derivative of the
    cutoff when differentiating the regularised power. *)
Lemma cz_profile_differential (p : R) (x : V) (b : R) :
  dif g (q x) (lin b) ->
  exists L : Hom V R^o, diff (fun z => real_power (T z) p) x L /\
    forall v, L v = p * real_power (T x) (p-1) * (1+b) * 2 * ip x v.
Proof.
move=> dg.
have op : inside x by exists 1; split=> //; exact: ltr01.
have dq := radial_quadratic_differential op.
have dc := norm_differential_compose_on hN hR hR (fun _ _ => I) dq dg.
have dt := norm_differential_add hR dq dc.
have dp := real_power_differential p (cz_denominator_positive x).
have dl := norm_differential_compose_on hN hR hR (fun _ _ => I) dt dp.
eexists; split; first exact dl.
move=> v; rewrite hom_compE.
change (p * real_power (T x) (p-1) * (2 * ip x v + 2 * ip x v * b) =
  p * real_power (T x) (p-1) * (1+b) * 2 * ip x v).
by ring.
Qed.

End RadialDenominator.
