(** OpenAI Lemma 2.4. The divergence of the regularised field
    is a nonnegative function supported in the unit ball. *)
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
From Federer Require Import NormDifferentialLocal.
From CalderonZygmund1952 Require Import ProfileCutoff CompactPartial RadialDenominator
  NewtonianDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NewtonianTrace.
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
Local Notation T := (@cz_denominator R m).
Local Notation p := (- m%:R / 2 : R).
Local Notation u := (fun x => real_power (T x) p).
Local Notation v := (fun x => real_power (T x) (p-1)).
Variable d : R -> R.
Local Notation G := (@cz_newtonian R m).
Local Notation A := (@cz_hessian R m d).

(** Source for [cz_trace_density]: OpenAI Lemma 2.4 and
    blueprint eq:weak:L2. Take the trace of the differential. *)
Definition cz_trace_density (x : V) := \sum_i A i i x.

(** Source for [cz_profile_shift]: Federer 5.2.10, p. 545.
    Factor the power with exponent one less from the trace. *)
Lemma cz_profile_shift (x : V) : u x = v x * T x.
Proof.
have tp := cz_denominator_positive x.
have eq := real_power_add_exponents_positive (p-1) 1 tp.
by rewrite subrK real_power_one_exponent ?ltW in eq.
Qed.

(** Source for [cz_trace_formula]: OpenAI Lemma 2.4.
    The two terms involving the square of the norm cancel. *)
Lemma cz_trace_formula (x : V) :
  cz_trace_density x = m%:R * v x * (g (q x) - q x * d (q x)).
Proof.
have one : \sum_(i < m) (i == i)%:R = (m%:R : R).
  transitivity (\sum_(i < m) (1 : R)).
  - by apply: eq_bigr=> i _; rewrite eqxx.
  by rewrite sumr_const card_ord.
have sq : \sum_i x i * x i = q x by [].
rewrite /cz_trace_density /cz_hessian sumrB -!mulr_suml one sq cz_profile_shift.
by rewrite /cz_denominator; ring.
Qed.

(** Source for [cz_trace_positive]: OpenAI Lemma 2.4.
    Nonnegativity uses the monotonicity of the cutoff. At the
    origin the trace has value m. *)
Lemma cz_trace_positive :
  (forall z, d z <= 0) ->
  (forall x, 0 <= cz_trace_density x) /\ cz_trace_density 0 = m%:R.
Proof.
move=> dn; split.
- move=> x; rewrite cz_trace_formula.
  apply: mulr_ge0; first exact (mulr_ge0 (ler0n R m) (real_power_nonnegative _ _)).
  have nn : 0 <= q x by rewrite -(inner_norm_sqr hB) sqr_ge0.
  rewrite subr_ge0; apply: (le_trans _ (andP (scalar_unit_cutoff_bounds laws _)).1).
  by move: (ler_wpM2l nn (dn (q x))); rewrite mulr0.
have z : q 0 = 0 by rewrite -(inner_norm_sqr hB) inner_norm0 expr2 mul0r.
by rewrite cz_trace_formula /cz_denominator z (scalar_unit_cutoff_lower laws (lexx 0))
  add0r real_power_one_base mul0r subr0 !mulr1.
Qed.

(** Source for [cz_exterior_square]: OpenAI Lemma 2.4.
    The cutoff and its derivative vanish at this argument. *)
Lemma cz_exterior_square (x : V) : 1 < N x -> 1 <= q x.
Proof.
by move=> far; rewrite /= -(inner_norm_sqr hB); exact (exprn_ege1 2 (ltW far)).
Qed.

(** Source for [cz_trace_compact]: OpenAI Lemma 2.4.
    Outside the unit ball the exterior field has zero divergence. *)
Lemma cz_trace_compact :
  (forall z, 1 <= z -> d z = 0) -> cz_supported 1 cz_trace_density.
Proof.
move=> off x far; have big := cz_exterior_square far.
by rewrite cz_trace_formula (scalar_unit_cutoff_upper laws big) (off _ big)
  mulr0 subrr mulr0.
Qed.

End NewtonianTrace.
