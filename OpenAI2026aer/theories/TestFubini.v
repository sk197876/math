(** OpenAI (2026), Lemma 2.4. The Fubini identity for the
    adjoint of the nonnegative smoothing kernel. *)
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
  ConvolutionFubini ScalarConvolution WeightedCancellation.
From Federer Require Import LocallyIntegrableVectorFieldUP SmoothingConvolutionUP
  MeasureIntegralUniqueness RealTranslationIntegral.
From Federer Require Import NormClassZeroArithmetic NormClassZeroTopology
  ScalarNormExtendedEmbedding TopologicalProductMaps BorelFiniteRealProduct
  BorelFunctionUP BorelFunctionBasic.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialKernels
  ReflectedTest PotentialGradient PotentialIdentity PotentialWeakSum
  PotentialFubini PotentialConvolution PotentialProfile PotentialOscillation
  TestConvolution TestAdjoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestFubini.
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
Local Notation line := (real_line_metric R).
Local Notation T := (@aer_adjoint R m).
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation valL := (@aer_integral_value R m vol).
Variables (k f : V -> R) (r s : R).
Hypotheses (sk : smooth k) (ok : cz_supported r k) (kn : forall z, 0 <= k z)
  (cf : cont f) (ofr : cz_supported s f).
Variable P : meas.
Local Notation nu := (mu P).
Local Notation mn := (aer_measure_law P).
Local Notation ev := (valm P).
Local Notation H x := (ev (fun y => k (x-y))).

(** Source for [aer_positive_adjoint]: blueprint lt:potential
    and Federer 2.6.2(4), p. 115. Integrate first against P
    and then in the opposite order. *)
Lemma aer_positive_adjoint :
  (forall z, 0 <= f z) ->
  int (fun x => H x * f x) (ev (T k f)).
Proof.
move=> fn.
have bf : continuous (fun x : X => (f x : line)).
  have incl := @euclidean_distribution_inner_to_norm R m.
  move=> x.
  exact (continuous_comp (continuous_comp (incl x)
    (@norm_class_zero_continuous_at R V R^o N abs hN hR _ _ x cf I))
    (@scalar_norm_real_identity_continuous R _)).
apply: (@aer_positive_fubini R m P (fun x y => k (x-y)*f x) _ (T k f)).
- apply: borel_finite_real_product.
  + exact (continuous_borel_function (cz_difference_continuous (norm_class_continuous (sk 0%N)))).
  exact (borel_function_composition (continuous_borel_function (@first_projection_continuous X X))
    (continuous_borel_function bf)).
- move=> x y; exact (mulr_ge0 (kn _) (fn _)).
- move=> x.
  have eq : (fun y => k (x-y)*f x) = (fun y => f x*k (x-y)) by apply: funext=> y; rewrite mulrC.
  rewrite eq [H x * _]mulrC.
  exact (@real_total_integral_scale R X _ mn _ _ (f x) (aer_translate_summable x sk ok P)).
- exact (aer_adjoint_integral sk ok cf ofr).
exact (aer_adjoint_summable sk ok cf ofr P).
Qed.
End TestFubini.
Section SignedTestFubini.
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
Local Notation line := (real_line_metric R).
Local Notation T := (@aer_adjoint R m).
Local Notation conv v k x := (act v (fun y => k (x-y))).
Local Notation valL := (@aer_integral_value R m vol).
Variables (k f : V -> R) (r s : R).
Hypotheses (sk : smooth k) (ok : cz_supported r k) (kn : forall z, 0 <= k z)
  (cf : cont f) (ofr : cz_supported s f).

(** Source for [aer_measure_adjoint]: blueprint lt:potential.
    Apply the preceding formula to f + |f| and |f|. Subtract
    first in the inner integral and then in the outer one. *)
Lemma aer_measure_adjoint (P : meas) :
  int (fun x => valm P (fun y => k (x-y))*f x) (valm P (T k f)).
Proof.
pose v x := `|f x|.
pose u x := f x + v x.
have cv : cont v := cz_absolute_continuous cf.
have cu : cont u := norm_class_zero_add hR cf cv.
have ov : cz_supported s v by move=> x far; rewrite /v (ofr far) normr0.
have ou : cz_supported s u by move=> x far; rewrite /u (ofr far) (ov _ far) addr0.
have un x : 0 <= u x by move: (ler_norm (-f x)); rewrite normrN /u /v; lra.
have iv := aer_positive_adjoint sk ok kn cv ov P (fun z => normr_ge0 (f z)).
have iu := aer_positive_adjoint sk ok kn cu ou P un.
have diff := real_total_integral_subtract mv iu iv.
have sub (p : V -> R) :
    (fun x => p x * u x - p x * v x) = (fun x => p x * f x).
  by apply: funext=> x; rewrite -mulrBr /u addrK.
rewrite sub in diff.
have eq : (fun y => T k u y - T k v y) = T k f.
  apply: funext=> y.
  have di := real_total_integral_subtract mv
    (aer_adjoint_integral sk ok cu ou y) (aer_adjoint_integral sk ok cv ov y).
  rewrite sub in di.
  by rewrite -(aer_integral_value_eq di) (aer_integral_value_eq (aer_adjoint_integral sk ok cf ofr y)).
have id := real_total_integral_subtract (aer_measure_law P)
  (aer_adjoint_summable sk ok cu ou P) (aer_adjoint_summable sk ok cv ov P).
by rewrite eq in id; rewrite (aer_integral_value_eq id).
Qed.

(** Source for [aer_signed_adjoint]: blueprint eq:lt:distribution-control.
    Subtract the integrals for the two positive measures. *)
Theorem aer_signed_adjoint (v : signed) :
  int (fun x => conv v k x * f x) (act v (T k f)).
Proof.
have eq : (fun x => conv v k x * f x) =
    (fun x => valm v.1 (fun y => k (x-y))*f x - valm v.2 (fun y => k (x-y))*f x).
  by apply: funext=> x; rewrite /aer_act mulrBl.
rewrite eq.
exact (real_total_integral_subtract mv (aer_measure_adjoint v.1) (aer_measure_adjoint v.2)).
Qed.
End SignedTestFubini.
