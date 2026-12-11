(** Federer (1969), 4.1.28, p. 385:
    the original mass approximants of 4.1.24,
    p. 380, have exact unsigned R^m charts
    by the simplex parametrisation and finite gluing.
    Reuse the same approximants and the same mass
    error to obtain condition (3), for positive m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet LipschitzUP LipschitzBasic CurrentSpaces FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed PolyhedralCurrentAlgebra PolyhedralCurrentFlat
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  RectifiableCurrentCharacterisationUP UnsignedCurrentChartUP
  IntegralPolyhedralUnsignedChart UnsignedCurrentChartPostcompose.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RectifiableSingleUnsignedChart.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Variable U : set (R_n R n).
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation C := (@current_space R h2 n U hU m).
Hypothesis hM : (0<m)%N.

(** Source for [rectifiable_image_approximant_unsigned_chart]:
    each original image approximant in 4.1.24
    has exactly one unsigned compact R^m chart,
    as used for (1) to (3) in 4.1.28,
    p. 385. Its source Euclidean dimension in
    4.1.24 may differ from m; the resulting
    chart dimension is exactly m. *)
Theorem rectifiable_image_approximant_unsigned_chart
    (K : smooth_compact_set hNX U) (Q : C) :
  @is_rectifiable_image_approximant R h2 n m U hU K Q ->
  @is_unsigned_current_chart R h2 n m U hU Q.
Proof.
move=> [d [V [hV [A [f [hImage [hLip [P [hPoly [hAK hValue]]]]]]]]]].
pose hP : @is_flat_current R h2 d m V hV P := ex_intro _ A (@integral_polyhedral_current_flat_supported R h2 d m
  V hV A P hPoly).
have hChartP := @integral_polyhedral_unsigned_chart_exists R h2 d m V hV A hM P hPoly.
have hImageChart := @unsigned_current_chart_postcompose R h2 d n m V U hV hU
  f hImage (@metric_lipschitz_is_local R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d)))
    (real_norm_metric_space hNX) V f hLip) P hP hChartP.
apply: (@unsigned_current_chart_congruence R h2 n m U hU
  (@polyhedral_lipschitz_image R h2 d n m V U hV hU A f hImage hLip P hPoly)
  Q hValue).
exact: hImageChart.
Qed.

(** Source for [rectifiable_supported_single_unsigned_chart]:
    preserve every original positive mass-approximation
    tolerance from the fixed-K definition, proving
    condition (3) of 4.1.28, p. 385,
    for positive-dimensional rectifiable currents. No
    mass or representation hypothesis is added. *)
Theorem rectifiable_supported_single_unsigned_chart
    (K : smooth_compact_set hNX U) (T : C) :
  @is_rectifiable_current_supported_in R h2 n m U hU K T ->
  @is_single_chart_mass_approximable_current R h2 n m U hU T.
Proof.
move=> hT epsilon hEpsilon.
have [Q [hQ hError]] := hT epsilon hEpsilon.
have hChart := @rectifiable_image_approximant_unsigned_chart K Q hQ.
have [Z [hZ [A [hA [f [hImage [hLip [hFlat hValue]]]]]]]] := hChart.
exists Z,hZ,A,hA,f,hImage,hLip,hFlat.
by rewrite hValue.
Qed.

(** Source for [rectifiable_current_single_unsigned_chart]:
    the positive-degree implication (1) to (3)
    in Federer 4.1.28, p. 385, with the
    literal original R_m(U) definition and exactly
    R^m as the parameter space. The compact
    index is extracted internally from rectifiability. *)
Theorem rectifiable_current_single_unsigned_chart (T : C) :
  @is_rectifiable_current R h2 n U hU m T ->
  @is_single_chart_mass_approximable_current R h2 n m U hU T.
Proof.
move=> [K hT]; exact: (@rectifiable_supported_single_unsigned_chart K T hT).
Qed.
End RectifiableSingleUnsignedChart.
