(** Giusti (2003), section 8.5 and the regular-boundary argument
    in section 10.3.  Both the coefficients in the gradient
    pullback and their first derivatives are Lipschitz on a
    compact part of the spherical chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates FieldCoordinateFunctional InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomCompositionDeterminant
  NormDifferentialUP NormRegularity NormRegularityOperations NormClassOneUP NormRegularityLinearMaps EssentialKernelDirectionalDerivative
  EllipticHessian EllipticIntegrationByParts GradientKernelConvolution CurrentMapDifferential
  EuclideanDistributionMeasureContext NormClassOneCompactLipschitz.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartGradientCoefficient.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation H := (Hom X X).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m m).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Local Notation a l q x := (D x (e l) q).

Lemma giusti_10_13_chart_gradient_coefficient_class l q j :
  norm_class GX GS strip (fun x => a l q x) j.
Proof.
pose c := hom_comp (@field_coordinate_functional R m q) (@hom_evaluation R m m (e l)).
have hc : norm_bounded_linear NH NS c.
  exists (1:R); split; first exact ler01.
  move=> P; rewrite mul1r /c hom_compE hom_evaluationE.
  exact: (@hom_entry_le_norm R m m P l q).
have hD := @elliptic_hilbert_differential_class R m m strip chart j
  (@giusti_8_5_ball_boundary_chart_regular R n r hr j.+1).
have hA := @norm_class_postcompose_linear R X H R^o NX NH NS GX GH GS strip D c j hc hD.
apply: (@norm_class_domain_agreement R X R^o NX NS GX GS strip _ _ j _ hA)=> x _.
by rewrite /c hom_compE hom_evaluationE.
Qed.

Theorem giusti_10_13_chart_gradient_coefficient_derivative l q i (K : set E) :
  compact K -> K `<=` strip ->
  exists (Da : X -> Hom X R^o) L0 L1,
    0 <= L0 /\ 0 <= L1 /\
    (forall x, strip x -> has_norm_differential NX NS strip (fun y => a l q y) x (Da x)) /\
    (forall x y, K x -> K y -> `|a l q x-a l q y| <= L0*NX (x-y)) /\
    forall x y, K x -> K y -> `|Da x (e i)-Da y (e i)| <= L1*NX (x-y).
Proof.
move=> hK hSub.
have [Da hDa] := (@norm_class_firstP R X R^o NX NS GX GS strip (fun x => a l q x)).1
  (@giusti_10_13_chart_gradient_coefficient_class l q 1%N).
have hd x (hx : strip x) := @norm_class_one_differential R X R^o NX NS strip _ Da hDa x hx.
have hA := @actual_directional_derivative_class R m R^o NS GS (fun x => a l q x) Da strip 1%N (e i)
  (@giusti_10_13_chart_gradient_coefficient_class l q 2%N) hd.
have hA1 := (@norm_class_firstP R X R^o NX NS GX GS strip (fun x => Da x (e i))).1 hA.
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
have [L0 [_ [hL0 hB0]]] := @norm_class_one_compact_lipschitz R X R^o NX NS GX GS
  strip K (fun x => a l q x) (ex_intro _ Da hDa) hSub hKT.
have [L1 [_ [hL1 hB1]]] := @norm_class_one_compact_lipschitz R X R^o NX NS GX GS
  strip K (fun x => Da x (e i)) hA1 hSub hKT.
exists Da,L0,L1; split; first exact hL0.
split; first exact hL1.
split; first exact hd.
split.
- move=> x y hx hy; have h := hB0 x y hx hy.
  by rewrite !real_norm_metric_distanceE in h.
move=> x y hx hy; have h := hB1 x y hx hy.
by rewrite !real_norm_metric_distanceE in h.
Qed.
End BoundaryChartGradientCoefficient.
