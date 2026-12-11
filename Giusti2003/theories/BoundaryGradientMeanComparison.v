(** Giusti (2003), section 10.2, equations (10.25)–(10.27).
    An arbitrary constant gradient gives an upper bound
    for the centred square.  Shift the coordinate means
    by the constant to keep the original gradient field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  RealNormUP NormMetric RealMetricBackground MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasurableFunctionUP
  MeasurableTotalBasic BorelFunctionBasic PartialFunctionBasic EllipticFrozenProductMeasurable TotalScalarMeasurability
  TotalScalarLpUP SummableRealFunctionUP EllipticFiniteTestIntegrals VectorDaniellPairingMeasurability
  GradientKernelConvolution ScalarCountableEmbedding ClassOneWeakHarmonic
  SummableRealArithmetic FiniteMeasureBoundedNorm VectorDaniellHypotheses HomSpaceNormTopology FiniteNormMetricPolish.
From GT2001 Require Import SobolevLonePassage.
From Giusti2003 Require Import BoundaryActualTraceErrors DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryFiniteGradientMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryGradientMeanComparison.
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

Local Notation G := (inner_norm_real_norm hH).
Local Notation M f := (@is_measure_measurable_function R E T mu (partial_function_total (f : E -> T))).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation buildE := (@giusti_10_61_assembled_gradientE R m k).
Local Notation coeff L i j := (L (e i) j).

Theorem giusti_10_27_gradient_mean_comparison mass b (L : H) :
  0 < mass -> mu setT=mass%:E ->
  M F -> I (fun x => (NH (F x-L))^+2) b ->
  exists avg d, (forall i j, I (f i j) (avg i j*mass)) /\
  I (fun x => (NH (F x-build avg))^+2) d /\ d <= b.
Proof.
move=> hm0 hmE hF hb.
have hSep : is_separable_normed_space G.
  have [d0 [p hp]] := @hom_space_finite_basis R X Y m e (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact: (@finite_norm_metric_separable R H NH G d0 p hp).
have hL := @measurable_total_constant R E T mu hm L.
have hG := @giusti_10_5_actual_field_difference_measurable R E H _ hH mu hm hSep F (fun _ => L) hF hL.
have [avg [d [hAvg [hD hBound]]]] :=
  @giusti_10_7_finite_gradient_centred_moment R m k E mu hm (fun x => F x-L) mass b hm0 hmE hG hb.
have eSub i j x : coeff (F x-L) i j=coeff (F x) i j-coeff L i j.
  have h := congr1 (fun y : Y => y j) (@hom_addE R X Y (F x-L) L (e i)).
  by rewrite subrK ffunE in h; rewrite h addrK.
pose gmean i j := avg i j+coeff L i j.
exists gmean,d; split.
- move=> i j.
  have hC := @finite_measure_constant_integral R E mu hm mass (coeff L i j) hmE.
  have hC0 : I (fun _ => coeff L i j) (coeff L i j*mass).
    by apply: (measure_integral_graph_equivalent _ hC)=> x z; rewrite real_total_integrand_graph.
  have h := @real_total_integral_add R E mu hm _ _ _ _ (hAvg i j) hC0.
  rewrite -mulrDl in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph eSub subrK.
split; last exact: hBound.
apply: (measure_integral_graph_equivalent _ hD)=> x z.
rewrite !real_total_integrand_graph.
suff -> : ((NH (F x-build gmean))^+2) = \sum_i \sum_j (coeff (F x-L) i j-avg i j)^+2 by [].
rewrite giusti_10_61_gradient_difference_square pair_bigA.
apply: eq_bigr=> -[i j] _ /=.
rewrite eSub /gmean; ring.
Qed.
End BoundaryGradientMeanComparison.
