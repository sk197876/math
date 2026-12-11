(** Giusti (2003), section 10.3, the regular-boundary part of
    Theorem 10.13. For a spherical chart, differentiate the
    transformed constant coefficients on the original smooth
    strip. The derivative entering (10.10) is locally Lipschitz. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanHomCompositionBound InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric Hom SymmetricForms EllipticSystemForms EllipticCompactEnergy
  EllipticHessian EssentialKernelDirectionalDerivative CurrentMapDifferential
  NormRegularity NormRegularityOperations NormRegularityBilinear NormClassOneUP NormDifferentialUP
  NormClassOneCompactLipschitz EuclideanDistributionMeasureContext.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BoundaryChartEnergyIntegral BoundaryFlatteningForms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartCoefficientDerivatives.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation HX := (Hom X X).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hHX := (@euclidean_hom_inner_productP R m m).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NHX := (inner_norm hHX).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GHX := (inner_norm_real_norm hHX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Variable r : R.
Hypothesis hr : 0 < r.
Variable A : S_m H R^o 2.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D (fun _ => A)).
Local Notation coef P Q x := (elliptic_form_value (Aflat x) P Q).

Theorem giusti_10_13_chart_coefficient_class (P Q : H) j :
  norm_class GX GS strip (fun x => coef P Q x) j.
Proof.
have hChart t := @giusti_8_5_ball_boundary_chart_regular R n r hr t.
have hD := @elliptic_hilbert_differential_class R m m strip chart j (hChart j.+1).
have hOn := @giusti_8_5_ball_boundary_chart_strip R n r.
have hC := @norm_class_compose_on R X X HX NX NX NHX GX GX GHX strip strip chart D j
  hOn (hChart j) hD.
have hOpen x (hx : strip x) : norm_domain_interior NX strip x.
  exact: (@norm_class_continuous R X X NX NX GX GX strip chart j (hChart j) x hx).1.
have hComp (B : H) : norm_class GX GH strip (fun x => hom_comp B (D (chart x))) j.
  exact: (@norm_class_bilinear R X H HX H NX NH NHX NH GX GH GHX GH strip
    (fun _ => B) (fun x => D (chart x)) (@hom_comp R X X Y) j
    (@euclidean_composition_hilbert_bilinear R m m k)
    (@norm_class_constant R X H NX NH GX GH strip B j hOpen) hC).
have hG := @norm_class_bilinear R X H H R^o NX NH NH NS GX GH GH GS strip
  (fun x => hom_comp P (D (chart x))) (fun x => hom_comp Q (D (chart x))) (elliptic_form_value A) j
  (@elliptic_constant_form_bilinear_bound R m k A) (hComp P) (hComp Q).
apply: (@norm_class_domain_agreement R X R^o NX NS GX GS strip _ _ j _ hG)=> x _.
by rewrite /giusti_8_5_chart_coefficient giusti_8_5_transformed_formE mul1r.
Qed.

Theorem giusti_10_13_chart_coefficient_partial_lipschitz (P Q : H) (v : X) (K : set E) :
  compact K -> K `<=` strip ->
  exists (d : X -> Hom X R^o) (L : R), 0 <= L /\
    (forall x, strip x -> has_norm_differential NX NS strip (fun y => coef P Q y) x (d x)) /\
    forall x y, K x -> K y -> `|d y v-d x v| <= L*NX (y-x).
Proof.
move=> hK hSub.
have hC t := @giusti_10_13_chart_coefficient_class P Q t.
have [d hd] := (@norm_class_firstP R X R^o NX NS GX GS strip (fun x => coef P Q x)).1 (hC 1%N).
have hD x (hx : strip x) := @norm_class_one_differential R X R^o NX NS strip _ d hd x hx.
have hP := @actual_directional_derivative_class R m R^o NS GS (fun x => coef P Q x) d strip 1%N v (hC 2%N) hD.
have hP1 := (@norm_class_firstP R X R^o NX NS GX GS strip (fun x => d x v)).1 hP.
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKT.
rewrite image_id in hKT.
have [L [_ [hL hLip]]] := @norm_class_one_compact_lipschitz R X R^o NX NS GX GS
  strip K (fun x => d x v) hP1 hSub hKT.
exists d,L; split; first exact hL.
split; first exact hD.
move=> x y hx hy.
have h := hLip y x hy hx.
by rewrite !real_norm_metric_distanceE in h.
Qed.
End BoundaryChartCoefficientDerivatives.
