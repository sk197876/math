(** OpenAI (2026), Lemma 2.4. The weak estimate for the
    difference of the regularisations at scales h and one. *)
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
  ConvolutionFubini.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialKernels
  ReflectedTest PotentialGradient PotentialIdentity PotentialWeakSum
  PotentialConvolution PotentialEntries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialWeak.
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
Variables (v : signed) (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed).
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R) (eta : V -> R)
  (a Z : R).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation K h i j := (cz_kernel_difference_at (A i j) h).
Local Notation rho h := (cz_kernel_dilate h eta).
Hypothesis kernel : aer_potential_kernel G A eta a Z.
Local Notation nf := (aer_potential_field kernel).
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation weak := (@aer_weak_estimate R m).
Local Notation D := (m%:R * (2*Z) + 2*L).
Local Notation cost := (fun j => \sum_i sizev (F i j) + sizev (g j)).
Variables (h : R) (hp : 0 < h) (h1 : h <= 1).
Hypothesis mp : (0 < m)%N.
Local Notation term := (fun j x => \sum_i conv (F i j) (K h i j) x + conv (g j) (W h j) x).

(** Source for [aer_column_estimate]: blueprint eq:lt:new-potential-bounds.
    Use the matrix estimate on each entry and the integral
    estimate on the term containing no derivative of a measure. *)
Lemma aer_column_estimate j :
  weak (fun x => term j x) (2 * D * cost j).
Proof.
have each i := aer_hessian_entry (F i j) kernel hp h1 i j.
have row := @aer_weak_sum R m
  (fun i x => conv (F i j) (K h i j) x) (fun i => 2 * Z * sizev (F i j)) mp each.
have wg := aer_primitive_entry (g j) kernel hp h1 j.
apply: (aer_weak_increase (aer_weak_pair (u := (fun x => term j x))
  row wg (fun x _ => ler_normD _ _))).
rewrite -mulr_sumr mulrA -[2 * D * _]mulrA.
apply: ler_wpM2l; first exact (ler0n R 2).
rewrite [D * _]mulrDr.
have ln : 0 <= 2 * L.
  by rewrite !mulr_ge0 ?ler0n //; exact (ltW (euclidean_unit_ball_volumeE R m).2).
have zn : 0 <= m%:R * (2*Z).
  exact (mulr_ge0 (ler0n R m) (mulr_ge0 (ler0n R 2) (aer_kernel_constant kernel))).
apply: lerD.
- apply: ler_wpM2r; last by rewrite lerDl.
  by apply: sumr_ge0=> i _; exact: aer_signed_mass_nonnegative.
by apply: ler_wpM2r; [exact: aer_signed_mass_nonnegative|rewrite lerDr].
Qed.

(** Source for [aer_potential_weak]: blueprint eq:lt:new-potential-bounds.
    The same weak constant works for every positive h at most
    one, before taking the limit to the density. *)
Theorem aer_potential_weak (eps : R) :
  aer_gradient_equation v F g -> aer_gradient_cost F g <= eps ->
  weak (fun x => conv v (rho h) x - conv v eta x)
    (m%:R * (2 * D) * eps).
Proof.
move=> eq small.
have total := @aer_weak_sum R m (fun j x => term j x) (fun j => 2 * D * cost j)
  mp aer_column_estimate.
have le : m%:R * (\sum_j 2 * D * cost j) <= m%:R * (2 * D) * eps.
  rewrite -mulr_sumr mulrA.
  apply: ler_wpM2l small.
  have op := ltW (euclidean_unit_ball_volumeE R m).2.
  have zn := aer_kernel_constant kernel.
  by rewrite !mulr_ge0 ?addr_ge0 ?mulr_ge0 ?ler0n // mulr_ge0 ?ler0n.
move=> t tp.
apply: (le_trans _ (aer_weak_increase total le tp)).
apply: (measure_mono mv)=> x [near gt]; split=> //.
by rewrite -(aer_potential_identity kernel hp h1 eq near).
Qed.

End PotentialWeak.
