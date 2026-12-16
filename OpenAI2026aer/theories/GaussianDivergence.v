(** OpenAI (2026), Lemma 2.9. The contribution of the
    tangential divergence to the signed mass identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff GaussianHorizontal.

From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From OpenAI2026aer Require Import ParametricField TangentTensor TubeTilt.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation.
From Federer Require Import CompactSupportFunctionUP RealMetricBackground.
From OpenAI2026aer Require Import GaussianCoordinates BundleCut ChartLocal
  ParametricDivergence GaussianProbes SignedTestError SignedChartAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianDivergence.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).
Hypothesis geo : aer_gaussian_chart S W A K phi psi C M E F l d.
Local Notation chart := (aer_gaussian_coordinates geo).
Local Notation ck := (aer_gaussian_compact geo).
Local Notation ka := (aer_gaussian_domain geo).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Variables (x : Y) (s : R) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W0 := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Local Notation err y := (6*d*W0 y + 4*tail y).
Local Notation H0 := (@aer_horizontal_test R n m S).
Local Notation test := (@aer_tilt_test R n m S).
Variables (g : V -> V) (D : V -> H).
Hypothesis lifted : aer_lifted_gaussian S A K psi M E l d x s f eta g D.
Local Notation div := (@aer_base_divergence R m n S D).
Local Notation td := (aer_parametric_divergence S K psi D).

(** Source for [aer_chart_cutoff_continuous]: blueprint lt:new-chart-tail.
    Continuity permits the use of the signed mass on the chart. *)
Lemma aer_chart_cutoff_continuous : continuous (f : Y -> line).
Proof.
have cf := (@norm_class_firstP R T R^o NT (fun t : R^o => `|t|) GT
  (scalar_absolute_value_norm R) setT f).2 (ex_intro _ _ (aer_cutoff_regular cut)).
move=> y; exact (@aer_scalar_continuous_at R m setT f y (norm_class_continuous cf) I).
Qed.

(** Source for [aer_gaussian_divergence_test]: blueprint lt:gaussian.
    The estimate holds on the whole coordinate space. *)
Lemma aer_gaussian_divergence_test :
  probe td /\ forall y,
    `|td y + rate y| <= (n%:R*(6*d))*W0 y + (n%:R*4)*tail y.
Proof.
have dg := aer_gaussian_field_class lifted.
have off := aer_gaussian_field_off lifted.
split; first exact (aer_parametric_divergence_test chart ck ka surface dg off).
move=> y; case: (pselect (K y))=> ky.
- destruct (aer_gaussian_field_estimates lifted ky) as [_ _ le _].
  rewrite (aer_parametric_divergence_on chart ck ka surface dg off (ka ky)).
  apply: (le_trans le).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have [fz ez] := aer_cutoff_outside cut ky.
by rewrite (aer_parametric_divergence_off _ _ _ ky)
  /aer_local_rate /aer_gaussian_weight /aer_local_gaussian fz ez
  !mul0r !mulr0 !addr0 normr0.
Qed.

Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (mm : is_measure mu)
  (pn : measure_measurable nu patch) (pm : measure_measurable mu patch).
Hypotheses (na : is_measure (coord nu)) (nr : is_radon_measure (coord nu))
  (ma : is_measure (coord mu)) (mr : is_radon_measure (coord mu)).
Variable q : R.
Local Notation action := (aer_mass_action na nr ma mr q).
Variable rho : set Y -> \bar R.
Hypothesis tv : aer_total_variation action rho.
Local Notation R0 := (radon_compact_integral (aer_total_measure tv) (aer_total_radon tv)).

(** Source for [aer_gaussian_divergence_mass]: blueprint
    eq:lt:gaussian-curved. The measure rho is the variation of
    the difference. Only the cut-off term involves eta. *)
Theorem aer_gaussian_divergence_mass (a : R) :
  aer_mass_excess S nu mu q div a ->
  `|a + action rate| <= (n%:R*(6*d))*R0 W0 + (n%:R*4)*R0 tail.
Proof.
move=> mass.
have [kt high] := aer_gaussian_divergence_test.
have eqn := aer_parametric_divergence_lift chart ck ka surface
  (aer_gaussian_field_class lifted) (aer_gaussian_field_off lifted).
rewrite -eqn in mass.
have value := aer_signed_chart_action mn mm pn pm (aer_gaussian_patch geo).2 na nr ma mr kt mass.
have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have cf := aer_chart_cutoff_continuous.
have kg := aer_local_rate_test x s ck cf fo.
have kw := aer_gaussian_weight_test x ck cf fo sp.
have ke := aer_gaussian_weight_test x ck (aer_cutoff_envelope cut) eo sp.
rewrite -value.
exact (aer_mass_action_error tv kt kg kw ke
  (mulr_ge0 (ler0n R n) (mulr_ge0 (ler0n R 6) (aer_gaussian_deviation geo)))
  (mulr_ge0 (ler0n R n) (ler0n R 4)) high).
Qed.
End GaussianDivergence.
