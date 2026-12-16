(** OpenAI (2026), Lemma 2.9. Change variables in both
    terms of the signed mass before applying total variation. *)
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
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation.
From OpenAI2026aer Require Import ParametricDivergence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedChartAction.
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
Variables (S : set X) (K : set Y) (phi : V -> T) (psi : T -> V).
Local Notation patch := (psi @` K).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation back := (aer_chart_lift phi psi K).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (mm : is_measure mu)
  (pn : measure_measurable nu patch) (pm : measure_measurable mu patch)
  (ps : patch `<=` S).
Hypotheses (na : is_measure (coord nu)) (nr : is_radon_measure (coord nu))
  (ma : is_measure (coord mu)) (mr : is_radon_measure (coord mu)).
Variable q : R.
Local Notation M := (aer_mass_action na nr ma mr q).

(** Source for [aer_signed_chart_action]: blueprint eq:st:scaled-daniell.
    The reference integral is initially a subset integral on S.
    The support of the lifted test lies inside the chart. *)
Theorem aer_signed_chart_action (f : Y -> R) (a : R) :
  probe f -> aer_mass_excess S nu mu q (back f) a -> M f = a.
Proof.
move=> kf [u [v [iu iv ->]]].
have ni := aer_chart_lift_integral mn pn iu.
have zero z (nz : ~ S z) : back f z = 0.
  by apply: aer_chart_lift_off; move=> pz; exact (nz (@ps _ pz)).
have vi := (@real_subset_integral_total R X mu S (back f) (back f) v%:E
  (fun _ _ => erefl) zero).1 iv.
have mi := aer_chart_lift_integral mm pm vi.
exact (aer_mass_action_value na nr ma mr q kf ni mi).
Qed.
End SignedChartAction.
