(** Giusti (2003), section 10.2. Each coordinate of a
    measurable quadratic gradient field belongs to L^2,
    with its norm bounded by the full gradient moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  RealNormUP NormMetric RealMetricBackground MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasurableFunctionUP
  MeasurableTotalBasic BorelFunctionBasic PartialFunctionBasic EllipticFrozenProductMeasurable TotalScalarMeasurability
  TotalScalarLpUP SummableRealFunctionUP EllipticFiniteTestIntegrals VectorDaniellPairingMeasurability
  GradientKernelConvolution ScalarCountableEmbedding ClassOneWeakHarmonic.
From GT2001 Require Import SobolevLonePassage.
From Giusti2003 Require Import CampanatoMean BoundaryScalarPairingMoment.
From Giusti2003 Require Import BoundarySummedDerivativeLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryGradientCoordinateLtwo.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation RT := (real_line_metric R).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable E : choiceType.
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable F : E -> H.
Local Notation f i j := (fun x : E => F x (e i) j).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem giusti_10_26_gradient_coordinate_ltwo b :
  @is_measure_measurable_function R E T mu (partial_function_total (F : E -> T)) ->
  I (fun x => (NH (F x))^+2) b ->
  forall i j, total_scalar_lp mu (2:R)%:E (f i j).
Proof.
move=> hF hb i j.
have hM : @is_measure_measurable_function R E ST mu (total_scalar_function (f i j)).
  apply: (@real_total_scalar_measurable R E mu hm).
  exact: (@measurable_total_borel_postcomposition R E T RT mu hm F _ hF
    (continuous_borel_function (@elliptic_hom_entry_continuous R m k i j))).
have hDom x : (f i j x)^+2 <= (NH (F x))^+2.
  have h : `|f i j x|^+2 <= (NH (F x))^+2.
    rewrite (ler_sqr (normr_ge0 _) (inner_norm_nonnegative hH (F x))).
    exact: (@hom_entry_le_norm R m k (F x) i j).
  by rewrite -normrX (ger0_norm (sqr_ge0 _)) in h.
exact: (@giusti_10_22_ltwo_of_dominating_moment R E mu hm (f i j)
  (fun x => (NH (F x))^+2) b hM hb hDom).1.
Qed.
End BoundaryGradientCoordinateLtwo.
