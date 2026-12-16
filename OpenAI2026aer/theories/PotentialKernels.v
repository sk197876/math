(** OpenAI (2026), Lemma 2.4. The estimates for the kernels in
    the distribution equation, with the input measures extended
    by zero to the whole space. *)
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
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts
  GradientDilation GradientTrace GradientSquare KernelDilation ExteriorKernel
  RegularisedWeak NewtonianDifferential NewtonianTrace NewtonianIntegral NewtonianWeak
  ConvolutionFubini RadialDenominator.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialKernels.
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
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R) (eta : V -> R)
  (a Z : R).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation K h i j := (cz_kernel_difference_at (A i j) h).
Local Notation rho h := (cz_kernel_dilate h eta).

(** Source for [aer_potential_kernel]: blueprint lt:potential,
    eq:lt:new-potential-bounds. The constants are independent
    of the scale, the coordinate indices and the input measure. *)
Record aer_potential_kernel : Prop := {
  aer_potential_field : cz_newtonian_field G A eta a;
  aer_kernel_constant : 0 <= Z;
  aer_primitive_mass : forall j h, 0 < h -> h <= 1 ->
    exists b, int (fun x => `|W h j x|) b /\ b <= L;
  aer_hessian_weak : forall (i j : 'I_m) (mu : set X -> \bar R)
    (u : X -> R) (h t M : R),
    is_measure mu -> is_borel_regular_measure mu -> (mu setT <= M%:E)%E ->
    0 < t -> 0 < h -> h <= 1 ->
    (forall x, N x < 2 -> integral mu (fun y => K h i j (x-y)) (u x)) ->
    (vol [set x | (N x < 2)%R /\ (t < `|u x|)%R] <= (Z*M/t)%:E)%E
}.

End PotentialKernels.
Section KernelChoice.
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

(** Source for [aer_unit_test_off]: blueprint lt:potential.
    A test centred in the ball of radius two and supported
    within unit distance vanishes outside the ball of radius three. *)
Lemma aer_unit_test_off (x : V) (f : V -> R) :
  N x < 2 -> cz_supported 1 f -> cz_supported 3 (fun y => f (x-y)).
Proof.
move=> near off y far; apply: off.
have tri := inner_norm_triangle hB x (-(x-y)).
rewrite inner_normN subKr in tri.
by lra.
Qed.

(** Source for [aer_radial_kernel_exists]: blueprint lt:potential,
    eq:lt:new-potential-bounds. Use the compact difference of two
    regularisations from Calderón–Zygmund, Chapter I. *)
Theorem aer_radial_kernel_exists :
  (0 < m)%N ->
  exists G A eta a Z, @aer_potential_kernel R m G A eta a Z /\
    forall x y, N x = N y -> eta x = eta y.
Proof.
move=> mp.
have [d [a [Z [nf zn weak]]]] := cz_newtonian_weak R mp.
exists (@cz_newtonian R m), (@cz_hessian R m d), (cz_trace_density d), a, Z.
split; last first.
- move=> x y eq.
  by rewrite !cz_trace_formula /cz_denominator -!(inner_norm_sqr hB) eq.
constructor=> //.
- by move=> j h hp h1; exact (cz_primitive_integral j mp hp h1).
move=> i j mu u h t M mm bm mass tp hp h1 ui.
pose k := cz_kernel_difference_at (@cz_hessian R m d i j) h.
have off : cz_supported 1 k := cz_difference_supported (cz_matrix_exterior nf i j) hp h1.
apply: (weak i j mu (B 0 3) [set x | N x < 2] u h t M 5 mm
  (borel_regular_borel_measurable mm bm) (@euclidean_closed_metric_ball_compact R m 0 3)
  mass _ tp hp h1).
- move=> z x hz hx.
  have nz : N z <= 3 by move: hz; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
  have tri := inner_norm_triangle hB z (-x).
  rewrite inner_normN in tri; rewrite inner_metric_distanceE.
  change (is_true (N x < 2)) in hx.
  by apply: (le_trans tri); rewrite (_ : (5:R) = 3+2); [exact (lerD nz (ltW hx))|ring].
move=> x hx.
have eq : (fun y => k (x-y)*chi (B 0 3) y) = (fun y => k (x-y)).
  apply: funext=> y.
  case: (pselect (B 0 3 y))=> hy.
  - by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) hy) mulr1.
  have far : 3 < N y.
    rewrite ltNge; apply/negP=> le; apply: hy.
    by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
  by rewrite (aer_unit_test_off hx off far) mul0r.
by rewrite eq; exact (ui x hx).
Qed.

(** Source for [aer_potential_kernel_exists]: blueprint lt:potential.
    Forget the radiality when only the kernel estimates are used. *)
Theorem aer_potential_kernel_exists :
  (0 < m)%N ->
  exists G A eta a Z, @aer_potential_kernel R m G A eta a Z.
Proof.
move=> mp.
have [G [A [eta [a [Z [ker _]]]]]] := aer_radial_kernel_exists mp.
by exists G, A, eta, a, Z.
Qed.

End KernelChoice.
