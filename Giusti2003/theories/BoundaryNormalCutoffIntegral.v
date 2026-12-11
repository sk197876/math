(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    The integral of the normal derivative of a cutoff crossing
    the flat face is minus its integral on that face. This is
    the normal component of integration by parts on the half-cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  EuclideanLebesgueDimensions EuclideanHeadFunctionFubini FiniteCoordinates CoordinateProjection
  InnerNorm InnerMetric InnerProductUP HilbertFormCompactness RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormDifferentialAffineLine NormClassOneUP NormRegularity
  NormClassOneDirectionalField NormHigherCurveDerivativeUP NormClassZeroTopology
  NormOpenDomainLaws NormDifferentialLinear Hom EuclideanHomInnerCharts EllipticSymbolOperator
  RealClassOneSegmentIntegral LebesgueOpenSegmentIntegral LebesgueScalarMeasure
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialProductSections
  SummableRealFunctionUP ParameterizedIntegral ParameterizedIntegralUP RealSubsetIntegralGraph RestrictedIntegralIdentity
  TotalScalarCutoff.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalCutoffIntegral.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation B := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m ord0).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation U := (@giusti_10_20_full_cube R n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation line := (@lebesgue_scalar_measure R).
Local Notation hLine := (@lebesgue_scalar_is_measure R).
Local Notation join y t := (@euclidean_join R n (y,t)).
Local Notation Ig f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Variables (psi : X -> R^o) (D : X -> Hom X R^o).
Hypotheses (hPsi : is_norm_class_one_field NX NS setT psi D)
  (hOff : forall x, ~ (U 1) x -> psi x=0 /\ D x=0).

Local Lemma giusti_10_29_normal_line_tangent (u : B) t :
  join u t = join u 0+t*:e.
Proof.
apply/ffunP=> i.
case: (unliftP ord0 i)=> [j ->|->].
- by rewrite !ffunE liftK lift_eqF /= scalar_scaleE mulr0 !addr0.
by rewrite !ffunE unlift_none eqxx /= scalar_scaleE mulr1 !add0r.
Qed.

Local Lemma giusti_10_29_normal_line_integral (u : B) :
  is_measure_integral line
    (real_total_integrand (fun t => if 0 < t then D (join u t) e else 0))
    (-psi (join u 0))%:E.
Proof.
pose F (t : R) := psi (join u t).
pose w (t : R) := D (join u t) e.
have hDiff t : has_norm_differential NS NS setT F t (@scalar_coefficient_linear_map R R^o (w t)).
  have h := @norm_differential_along_affine_line R X R^o NX NS GX GS setT psi (join u 0) e t
    (D (join u t)) ltac:(rewrite -(giusti_10_29_normal_line_tangent u t);
      exact: (@norm_class_one_differential R X R^o NX NS setT psi D hPsi (join u t) Logic.I)).
  have e0 : hom_comp (D (join u t)) (@scalar_coefficient_linear_map R X e) =
      @scalar_coefficient_linear_map R R^o (w t).
    by apply: hom_ext=> s; rewrite hom_compE /scalar_coefficient_linear_map /= linearZ.
  have eF : F = fun s => psi (join u 0+s*:e).
    by apply: funext=> s; rewrite /F -(giusti_10_29_normal_line_tangent u s).
  by rewrite e0 -eF in h.
have hw : norm_class_zero NS NS setT w.
  have hC := @norm_class_one_directional_continuous R X R^o NX NS GX GS setT psi D e hPsi.
  have h := @norm_class_zero_along_affine_line R X R^o NX NS GX setT _ (join u 0) e hC.
  have eW : w = fun s => D (join u 0+s*:e) e.
    by apply: funext=> s; rewrite /w -(giusti_10_29_normal_line_tangent u s).
  by rewrite eW.
have hEnd : F 1 = 0.
  have hx : ~ (U 1) (join u 1).
    move=> h; have h0 := h ord0.
    by rewrite euclidean_join_head ltxx andbF in h0.
  exact ((@hOff (join u 1) hx).1).
have hInt := @real_class_one_segment_integral R F w 0 1 ler01 hDiff hw.
rewrite hEnd sub0r in hInt.
have hOpen := @lebesgue_closed_open_segment_integral R w 0 1 _ hInt.
apply: (@real_subset_integral_total R R line `]0,1[ w _ _ _ _).1 hOpen.
- move=> t; rewrite /= in_itv /= => /andP[ht _].
  by rewrite ht.
move=> t ht.
case h0: (0 < t)=> //.
have ht1 : 1 <= t.
  rewrite leNgt; apply/negP=> h; apply: ht.
  by rewrite /= in_itv /= h0 h.
have hn : ~ (U 1) (join u t).
  move=> h; have /andP[_ hT] := h ord0.
  by rewrite euclidean_join_head ltNge ht1 in hT.
by rewrite (@hOff _ hn).2 hom_zeroE.
Qed.

Theorem giusti_10_29_half_cube_normal_cutoff_integral b :
  is_measure_integral (measure_restrict Leb (Q 1)) (real_total_integrand (fun x => D x e)) b%:E ->
  is_measure_integral (@euclidean_lebesgue_measure R n)
    (real_total_integrand (fun y : B => -psi (join y 0))) b%:E.
Proof.
move=> hI.
have [hUM _] := @giusti_10_7_half_cube_volume R n 1 ltr01.
have hSub := (@restricted_integral_zero_extension_iff R E Leb hLeb (Q 1) _ _ hUM).1 hI.
pose f (x : E) := if 0 < x ord0 then D x e else 0.
have h0 : Ig f b.
  apply: (@real_subset_integral_total R E Leb (Q 1) (fun x => D x e) f b%:E _ _).1 hSub.
  - move=> x hx.
    have hi := (@giusti_10_20_full_cube_half R n 1 ltr01).
    have hx0 : (([set x : E | 0 < x ord0]) `&` U 1) x by rewrite hi.
    by rewrite /f hx0.1.
  move=> x hx; rewrite /f; case h0: (0 < x ord0)=> //.
  have hOff0 : ~ U 1 x.
    move=> h; apply: hx.
    by rewrite -(@giusti_10_20_full_cube_half R n 1 ltr01).
  by rewrite (@hOff x hOff0).2 hom_zeroE.
have hOuter := @euclidean_head_function_fubini R n (real_total_integrand f) b%:E h0.
apply: (measure_integral_graph_equivalent _ hOuter)=> y z.
rewrite real_total_integrand_graph.
have hSec := giusti_10_29_normal_line_integral y.
have he : is_measure_integral line
    (partial_product_vertical_section (partial_function_precompose (@euclidean_join R n) (real_total_integrand f)) y)
    (-psi (join y 0))%:E.
  apply: (measure_integral_graph_equivalent _ hSec)=> t v.
  change (partial_function_graph (real_total_integrand (fun s => if 0 < s then D (join y s) e else 0)) t v <->
    partial_function_graph (real_total_integrand f) (join y t) v).
  by rewrite !real_total_integrand_graph /f euclidean_join_head.
split.
- move=> h; exact: measure_integral_unique he ((parameterized_integral_specification _ _ y z).1 h).
move=> <-; exact: (parameterized_integral_specification _ _ y _).2 he.
Qed.
End BoundaryNormalCutoffIntegral.
