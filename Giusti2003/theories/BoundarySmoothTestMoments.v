(** Giusti (2003), section 8.4 and Theorem 10.3, p. 352.
    The smooth compact test sequence has measurable values and
    actual gradients with finite quadratic moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormClassOneUP NormRegularity NormClassZeroArithmetic NormClassZeroTopology CurrentMapDifferential
  EuclideanDistributionMeasureContext SmoothCompactSet
  EllipticSystemForms EllipticTestExtension EllipticTestGradient EllipticCompactTestNorm EllipticLocalMeasurability
  EllipticL2SquaredIntegral EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar RealPower ExtendedPositivePower RealPowerNaturalHausdorff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySmoothTestMoments.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation HN := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HN))).
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation d S f := (@current_map_differential R m k S f).

Theorem giusti_10_3_smooth_test_quadratic_moments (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  (exists a, MY theta /\ I (fun x => (NY (theta x))^+2) a) /\
  (exists b, MH (d setT theta) /\ I (fun x => (NH (d setT theta x))^+2) b).
Proof.
move=> hTheta.
have [hClass [C [hC [hCU hOff]]]] := hTheta.
have hCN := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hC.
change (@compact NT ((fun x : X => x) @` C)) in hCN.
rewrite image_id in hCN.
pose K := @Build_smooth_compact_set R X NX GX U C hCU hCN.
have norm_square (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot) (f : X -> V) :
    norm_class_zero NX (inner_norm hV) U f ->
    (forall x, U x -> ~ C x -> f x=0) ->
    exists a, is_measure_measurable_function mu (partial_function_total (f : E -> inner_metric_space hV)) /\
      I (fun x => (inner_norm hV (f x))^+2) a.
  move=> hf hSupp.
  have [hM [a [ha [ha0 _]]]] := @elliptic_compact_test_l2_finite R m V dot hV U K f hf hSupp.
  have hI := @elliptic_total_l2_squared_integral R E mu V dot hV f hm hM.
  rewrite ha /extended_positive_power real_power_natural_exponent // in hI.
  by exists (a^+2).
split.
- exact: (@norm_square Y (@euclidean_inner_product R k) hY theta
    (@norm_class_continuous R X Y NX NY GX GY U theta 0%N (hClass 0%N)) (fun x _ => hOff x)).
have [hOn _] := @elliptic_test_restricted_gradient R m k U theta hTheta.
have hC0 := @elliptic_gradient_hilbert_continuous R m k U theta (hClass 1%N).
have hD0 x (hx : U x) (hCx : ~ C x) : d U theta x = 0.
  rewrite -(@hOn x hx).
  exact: (@elliptic_test_gradient_support R m k theta C hC hOff x hCx).
have [b [hM hb]] := @norm_square H (@euclidean_hom_inner_product R m k) hH (d U theta) hC0 hD0.
have hWhole := (@elliptic_test_whole_extension R m k U theta hTheta).1.
have hFull0 := @elliptic_gradient_hilbert_continuous R m k setT theta (hWhole 1%N).
have hDM := @elliptic_restricted_continuous_field_measurable R m H (@euclidean_hom_inner_product R m k)
    hH setT U (d setT theta) (fun _ _ => Logic.I) hFull0.
exists b; split=> //.
apply: (@measure_integral_almost_equal R E mu hm _ _ _ hb).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
exists (((NH (d setT theta x))^+2)%:E); rewrite !real_total_integrand_graph.
by rewrite hOn.
Qed.
End BoundarySmoothTestMoments.
