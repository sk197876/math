(** Giusti (2003), Theorem 3.7, pp. 91–92. The case p=1
    starts by integrating the corresponding derivative along a
    coordinate line from minus infinity to the point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  FiniteCoordinates RealNormUP Hom NormDifferentialUP NormClassOneUP NormClassOneDirectionalField
  NormDifferentialAffineLine NormHigherCurveDerivativeUP RealMetricBackground RealCompactPrimitiveIntegral
  LebesgueScalarMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff EllipticGradientTestBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevCoordinatePrimitive.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation I g a := (is_measure_integral Leb (real_total_integrand g) a%:E).
Variable i : 'I_m.
Local Notation e := (@coordinate_basis R m i).
Variable (u : X -> R^o) (D : X -> Hom X R^o).
Hypothesis hU : is_norm_class_one_field NX NS setT u D.

Theorem giusti_3_7_coordinate_primitive_bound (z : X) (b c M : R) : 0 < M -> z i=0 ->
  (forall x : X, M < `|x i| -> u x=0 /\ D x=0) ->
  I (fun t => `|D (z+t*:e) e|) c -> `|u (z+b*:e)| <= c.
Proof.
move=> hM hz hSupport hc.
pose F t := u (z+t*:e).
pose G t := D (z+t*:e) e.
have hDF t : has_norm_differential NS NS setT F t (@scalar_coefficient_linear_map R R^o (G t)).
  have h := @norm_differential_along_affine_line R X R^o NX NS GX GS setT u z e t (D (z+t*:e))
    (@norm_class_one_differential R X R^o NX NS setT u D hU (z+t*:e) Logic.I).
  have he : hom_comp (D (z+t*:e)) (scalar_coefficient_linear_map e) = scalar_coefficient_linear_map (G t).
    apply: hom_ext=> s; rewrite hom_compE /scalar_coefficient_linear_map /=.
    have hL := hom_linear (D (z+t*:e)) s e 0.
    change (D (z+t*:e) (s*:e+0) = s*:D (z+t*:e) e+D (z+t*:e) 0) in hL.
    by rewrite !addr0 linear0 addr0 in hL.
  by rewrite -he.
have hG : norm_class_zero NS NS setT G.
  exact: (@norm_class_zero_along_affine_line R X R^o NX NS GX setT (fun x => D x e) z e
    (@norm_class_one_directional_continuous R X R^o NX NS GX GS setT u D e hU)).
have eCoord t : (z+t*:e) i=t.
  rewrite /coordinate_basis !ffunE hz eqxx.
  change ((0:R)+t*1=t).
  by rewrite mulr1 add0r.
have hOff t : M < `|t| -> F t=0 /\ G t=0.
  move=> ht.
  have [h0 h1] := @hSupport (z+t*:e) ltac:(by rewrite eCoord).
  by split; rewrite /F /G ?h0 ?h1 ?hom_zeroE.
have hLeft := @real_compact_primitive_left_integral R F G M hM hDF hG
  (fun t ht => (hOff t ht).1) (fun t ht => (hOff t ht).2) b.
pose S := [set t : RT | t <= b].
pose f := total_scalar_cutoff S G.
have hf : I f (F b).
  exact: (@real_subset_integral_total R RT Leb S G f _
    (fun t ht => total_scalar_cutoff_on G ht) (fun t ht => total_scalar_cutoff_off G ht)).1 hLeft.
have hL t : -`|G t| <= f t.
  case: (pselect (S t))=> ht.
  - rewrite /f total_scalar_cutoff_on // -lerN2 opprK -normrN.
    exact: ler_norm.
  by rewrite /f total_scalar_cutoff_off // oppr_le0 normr_ge0.
have hR t : f t <= `|G t|.
  case: (pselect (S t))=> ht; first by rewrite /f total_scalar_cutoff_on // ler_norm.
  by rewrite /f total_scalar_cutoff_off // normr_ge0.
have hNeg := @real_total_integral_scale R RT Leb hm _ c (-1) hc.
have eNeg : (fun t => (-1)*`|G t|) = fun t => -`|G t|.
  by apply: funext=> t; rewrite mulN1r.
have hNeg0 : I (fun t => -`|G t|) (-c) by rewrite eNeg mulN1r in hNeg.
have ha := @elliptic_total_integral_le R RT Leb hm _ _ _ _ hNeg0 hf hL.
have hb := @elliptic_total_integral_le R RT Leb hm _ _ _ _ hf hc hR.
by rewrite -/F ler_norml ha hb.
Qed.
End SobolevCoordinatePrimitive.
