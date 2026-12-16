(** Calderón–Zygmund (1952), Chapter I. Square integral
    comparison of the convolution operators. *)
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
From Federer Require Import LocallyIntegrableVectorFieldUP
  GloballySummableFieldLocalIntegrability ScalarVectorIntegralIdentification
  ScalarNormMetricCompleteness LocalUniquenessExample SmoothingConvolutionUP
  SummableRealNormed CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  CompactSmoothConvolutionDirectional MeasureIntegralUniqueness.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts
  ScalarConvolution SymmetricEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionEnergy.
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
Local Notation conv := (is_smoothing_convolution hR).
Local Notation local_int := (@is_locally_integrable_vector_field R V R^o N abs hN hR vol).
Local Notation apply_k k f g := (forall x : V, int (fun y => k (x-y)*f y) (g x)).
Variables (r s : R) (F : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R).
Hypotheses (sf : forall j, smooth (F j)) (ofr : forall j, cz_supported r (F j))
  (sa : forall i j, smooth (A i j)) (oa : forall i j, cz_supported r (A i j))
  (grad : forall i j, cz_partial i (F j) (A i j))
  (sym : forall i j, A i j = A j i).
Local Notation tr := (fun z => \sum_i A i i z).
Variable f : V -> R.

(** Source for [cz_trace_convolution]: blueprint eq:weak:L2.
    Convolution commutes with the finite sum defining the trace. *)
Lemma cz_trace_convolution (G : 'I_m -> 'I_m -> V -> R) :
  (forall i j, conv (A i j) f (G i j)) ->
  apply_k tr f (fun x => \sum_i G i i x).
Proof.
move=> cg x.
have eq : (fun y => (\sum_i A i i (x-y))*f y) =
    (fun y => \sum_i A i i (x-y)*f y).
  by apply: funext=> y; rewrite big_distrl.
rewrite /= eq.
exact (@cz_sum_integral R X vol mv [the finType of 'I_m]
  (fun i y => A i i (x-y)*f y) (fun i => G i i x)
  (fun i => cz_convolution_integral (cg i i) x)).
Qed.

(** Source for [cz_convolution_energy]: blueprint eq:weak:L2.
    Convolve the vector field before computing the symmetric
    differential. Its trace controls every entry. *)
Theorem cz_convolution_energy (u : R) :
  local_int f -> cz_supported s f ->
  (forall g, apply_k tr f g -> exists b, int (fun x => (g x)^+2) b /\ b <= u) ->
  forall i j, exists (g : V -> R) a,
    [ /\ apply_k (A i j) f g, int (fun x => (g x)^+2) a & a <= u ].
Proof.
move=> lf off bound i j.
have [W cw] := choice (fun k => cz_convolution_exists lf (sf k) (ofr k)).
have row k := choice (fun l => cz_convolution_exists lf (sa k l) (oa k l)).
pose G k := projT1 (row k).
have cg k l : conv (A k l) f (G k l) := projT2 (row k) l.
have sw k := cz_convolution_smooth lf (sf k) (ofr k) (cw k).
have sg k l := cz_convolution_smooth lf (sa k l) (oa k l) (cg k l).
have ow k := @cz_convolution_supported R m f (F k) (W k) r s (ofr k) off (cw k).
have og k l := @cz_convolution_supported R m f (A k l) (G k l) r s (oa k l) off (cg k l).
have dg k l : cz_partial k (W l) (G k l) :=
  cz_convolution_partial lf (sf l) (ofr l) (oa k l) (grad k l) (cw l) (cg k l).
have gs k l : G k l = G l k.
  have gc := cg k l; rewrite (sym k l) in gc.
  exact (smoothing_convolution_unique gc (cg l k)).
have [b [bi bu]] := bound _ (cz_trace_convolution cg).
have [a [ai ab]] := cz_component_energy sw ow sg og dg gs i j bi.
exists (G i j), a; split=> //.
- exact (cz_convolution_integral (cg i j)).
exact (le_trans ab bu).
Qed.

End ConvolutionEnergy.
