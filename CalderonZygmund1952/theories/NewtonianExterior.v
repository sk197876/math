(** OpenAI Lemma 2.4. The field and its differential have the
    required homogeneities outside the unit ball. *)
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
  NewtonianDifferential NewtonianTrace ExteriorKernel.
From Federer Require Import RealPowerContinuity RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NewtonianExterior.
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

(** Source for [cz_exterior_profile]: OpenAI Lemma 2.4 and Federer
    5.2.10, p. 545. The unit cutoff vanishes, and the negative
    half power of the squared norm simplifies. *)
Lemma cz_exterior_profile (x : V) :
  1 < N x -> T x = N x ^+ 2 /\ u x = (N x ^+ m)^-1.
Proof.
move=> far; have big := cz_exterior_square far.
have tp := lt_trans ltr01 far.
have nz : x != 0 by rewrite -(@inner_norm_gt0 _ _ _ hB).
have tx : T x = q x by rewrite /cz_denominator (scalar_unit_cutoff_upper laws big) addr0.
split; first by rewrite tx inner_norm_sqr.
by rewrite /= tx -norm_power_half // real_power_negative_exponent //
  real_power_natural_exponent ?ltW.
Qed.

(** Source for [cz_exterior_powers]: OpenAI Lemma 2.4 and
    blueprint eq:cancel:difference. The second radial factor
    has degree two less than the first. *)
Lemma cz_exterior_powers (x : V) (s : R) :
  0 < s -> 1 < N x -> 1 < N (s *: x) ->
  u x = s^+m * u (s *: x) /\
  v x = s^+m * s^+2 * v (s *: x).
Proof.
move=> sp far away.
have [tx ux] := cz_exterior_profile far.
have [ty uy] := cz_exterior_profile away.
have eq : u x = s^+m * u (s *: x).
  rewrite ux uy inner_normZ (ger0_norm (ltW sp)) exprMn invfM.
  by rewrite mulrA mulfV ?mul1r // gt_eqF ?exprn_gt0.
split=> //.
rewrite !cz_profile_shift ty inner_normZ (ger0_norm (ltW sp)) exprMn -tx in eq.
apply: (mulIf (lt0r_neq0 (cz_denominator_positive x))).
by rewrite eq ty inner_normZ (ger0_norm (ltW sp)) exprMn -tx; ring.
Qed.

(** Source for [cz_newtonian_exterior]: OpenAI Lemma 2.4.
    The coordinate contributes one power of the dilation. *)
Lemma cz_newtonian_exterior j x s :
  0 < s -> 1 < N x -> 1 < N (s *: x) ->
  G j x = s^+m/s * G j (s *: x).
Proof.
move=> sp far away.
rewrite /cz_newtonian (cz_exterior_powers sp far away).1 ffunE.
have scale : s *: x j = s * x j by [].
by rewrite scale; field; rewrite (gt_eqF sp).
Qed.

(** Source for [cz_hessian_exterior]: OpenAI Lemma 2.4 and
    blueprint eq:cancel:difference. Both coordinate factors
    cancel the two extra inverse powers. *)
Lemma cz_hessian_exterior (i j : 'I_m) :
  (forall z, 1 <= z -> d z = 0) -> cz_exterior_kernel (A i j).
Proof.
move=> off x s sp far away.
have [eu ev] := cz_exterior_powers sp far away.
rewrite /cz_hessian (off _ (cz_exterior_square far)) (off _ (cz_exterior_square away))
  eu ev !ffunE.
have scale k : s *: x k = s * x k by [].
by rewrite !scale; ring.
Qed.

End NewtonianExterior.
