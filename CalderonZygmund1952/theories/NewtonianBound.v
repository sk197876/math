(** OpenAI Lemma 2.4. The first derivative kernel has an
    integrable majorant independent of the regularisation. *)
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
  NewtonianDifferential NewtonianTrace ExteriorKernel NewtonianExterior
  CellIntegrals GradientTrace GradientDilation.
From Federer Require Import EuclideanCoordinateMetric EssentialKernelRadialPowerIntegral
  StieltjesDistributionFunction.
From Federer Require Import RealPowerContinuity RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NewtonianBound.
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
Local Notation G := (@cz_newtonian R m).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation rad := (@essential_kernel_ball_power_integrand R m (1 - m%:R) 1).

(** Source for [cz_power_bound]: OpenAI Lemma 2.4.
    Adding the cutoff can only decrease the negative power. *)
Lemma cz_power_bound (x : V) :
  (0 < m)%N -> 0 < N x -> u x <= (N x ^+ m)^-1.
Proof.
move=> mp xp.
have tp := cz_denominator_positive x.
have sq : 0 < q x by rewrite -(inner_norm_sqr hB) exprn_gt0.
have cmp : q x <= T x.
  by rewrite /cz_denominator lerDl; exact (andP (scalar_unit_cutoff_bounds laws _)).1.
have pp : 0 < (m%:R : R)/2 by rewrite divr_gt0 ?ltr0n.
have low := real_power_monotone (ltW sq) cmp pp.
have nz : x != 0 by rewrite -(@inner_norm_gt0 _ _ _ hB).
rewrite /= mulNr real_power_negative_exponent //.
rewrite -(real_power_natural_exponent m (ltW xp)) (norm_power_half _ nz).
by rewrite lef_pV2 //; apply: real_power_strictly_positive.
Qed.

(** Source for [cz_newtonian_bound]: OpenAI Lemma 2.4 and Federer
    5.2.7, p. 542. The coordinate supplies a power of the radius. *)
Lemma cz_newtonian_bound (j : 'I_m) (x : V) :
  (0 < m)%N -> 0 < N x -> `|G j x| <= N x / (N x ^+ m).
Proof.
move=> mp xp; rewrite /cz_newtonian normrM (ger0_norm (real_power_nonnegative _ _)).
exact (ler_pM (normr_ge0 _) (real_power_nonnegative _ _)
  (euclidean_coordinate_norm_bound j x) (cz_power_bound mp xp)).
Qed.

(** Source for [cz_primitive_bound]: OpenAI Lemma 2.4.
    The same radial majorant applies to both scales. At zero
    both terms vanish, also when the dimension is one. *)
Lemma cz_primitive_bound (j : 'I_m) (h : R) :
  (0 < m)%N -> 0 < h -> h <= 1 ->
  forall x, `|W h j x| <= 2 * rad x.
Proof.
move=> mp hp h1 x.
rewrite /essential_kernel_ball_power_integrand.
case: (ltP 0 (N x))=> xp.
- case: (leP (N x) 1)=> x1.
  + rewrite andbT real_power_add_exponents_positive // (real_power_one_exponent (ltW xp))
      real_power_negative_exponent // (real_power_natural_exponent m (ltW xp)).
    have ip : 0 < h^-1 by rewrite invr_gt0.
    have bp : 0 < (h^+m)^-1 * h by rewrite mulr_gt0 // invr_gt0 exprn_gt0.
    have yp : 0 < N (h^-1 *: x) by rewrite inner_normZ (ger0_norm (ltW ip)) mulr_gt0.
    have first := ler_wpM2l (ltW bp) (cz_newtonian_bound j mp yp).
    rewrite inner_normZ (ger0_norm (ltW ip)) exprMn in first.
    have same : (h^+m)^-1 * h * (h^-1 * N x / ((h^-1)^+m * N x ^+ m)) =
        N x / (N x ^+ m).
      by rewrite exprVn; field; rewrite ?(gt_eqF hp) ?(gt_eqF (exprn_gt0 m hp))
        ?(gt_eqF (exprn_gt0 m xp)).
    rewrite same in first.
    rewrite /cz_gradient_difference mulr_natl mulr2n.
    apply: (le_trans (ler_normB _ _)); rewrite normrM (ger0_norm (ltW bp)).
    exact (lerD first (cz_newtonian_bound j mp xp)).
  by rewrite andbF (cz_gradient_supported (@cz_newtonian_exterior R m j) hp h1 x1)
    normr0 mulr0.
have eq : x = 0 by apply/eqP; move: xp; rewrite leNgt inner_norm_gt0 negbK.
by rewrite andFb /cz_gradient_difference /cz_newtonian eq scaler0 ffunE !mul0r
  !mulr0 subrr normr0.
Qed.

End NewtonianBound.
