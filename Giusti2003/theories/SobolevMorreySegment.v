(** Giusti (2003), Theorem 3.8, p. 93. The scalar difference
    along the segment from x to z is bounded by the segment integral
    of the gradient length, times the length of the segment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassZeroTopology InnerConvex
  NormDifferentialAffineLine Hom RealMetricBackground RestrictedIntegralIdentity SubsetIntegralNullReplacement
  SobolevTaylorTimeIntegral LebesgueScalarMeasure LebesgueCharacteristicQuotients MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureAlmostUP AdmissibleDeformationRectifiableRestriction MeasureIntegralComparison MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic EllipticGradientTestBound LocalUniquenessExample.
From GT2001 Require Import PotentialMeanRay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreySegment.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation RT := (real_line_metric R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (@sobolev_taylor_time_domain R).
Local Notation mu := (measure_restrict (@lebesgue_scalar_measure R) T).
Local Notation hm := (measure_restrict_is_measure (@lebesgue_scalar_is_measure R) T).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Variable g : X -> R^o.
Hypotheses (hU : is_norm_class_one_field NX NS setT u D)
  (hG : norm_class_zero NX NS setT g)
  (hBound : forall x w, `|D x w| <= g x*NX w).

Local Lemma giusti_3_8_scalar_line_continuous (f : R^o -> R^o) :
  norm_class_zero NS NS setT f -> continuous (f : RT -> RT).
Proof.
move=> hF s.
have h := @norm_class_zero_continuous_at R R^o R^o NS NS GS GS setT f s hF Logic.I.
exact: (continuous_comp (continuous_comp (@scalar_line_to_norm_continuous R s) h)
  (@scalar_norm_to_line_continuous R (f s))).
Qed.

Theorem giusti_3_8_segment_gradient_bound (x z : X) :
  exists a, I (fun t => g (x+t*:(z-x))) a /\ `|u x-u z| <= NX (z-x)*a.
Proof.
pose v := z-x.
pose f t := D (x+t*:v) v.
pose G t := g (x+t*:v).
have hGc := @norm_class_zero_along_affine_line R X R^o NX NS GX setT g x v hG.
have hGcont : continuous (G : RT -> RT) := giusti_3_8_scalar_line_continuous hGc.
have [a [_ hA]] := @sobolev_taylor_continuous_time_integral R G hGcont.
have hConv : @is_inner_convex R X setT by [].
have hLine := @gt_7_16_segment_integral R m setT u D x v 1 hConv hU (@ler01 R) Logic.I Logic.I.
have e : x+1*:v=z by rewrite scale1r /v addrC subrK.
rewrite e in hLine.
have hLineT : is_measure_subset_integral (@lebesgue_scalar_measure R) T
    (real_total_integrand f) (u z-u x)%:E.
  apply: (@subset_integral_null_replacement R R (@lebesgue_scalar_measure R) _
    (`[0,1] : set (real_line_metric R)) T [set 1] _ (@lebesgue_scalar_is_measure R)
    (@lebesgue_scalar_singleton R 1) _ hLine).
  move=> t hn; rewrite /sobolev_taylor_time_domain /= in_itv /=.
  have hNe : t != 1 by apply/eqP=> he; exact: hn he.
  by rewrite [t < 1]lt_neqAle hNe.
have hB : I f (u z-u x) := (@restricted_integral_zero_extension_iff R R
  (@lebesgue_scalar_measure R) (@lebesgue_scalar_is_measure R) T _ _
  (@sobolev_taylor_time_domain_measurable R)).2 hLineT.
pose b := u z-u x.
exists a; split; first exact: hA.
have hRight := @real_total_integral_scale R R mu hm G a (NX v) hA.
have hLeft := @real_total_integral_scale R R mu hm f b (-1) hB.
have hUp : b <= NX v*a.
  apply: (@elliptic_total_integral_le R R mu hm _ _ _ _ hB hRight)=> t.
  by rewrite mulrC; exact: le_trans (ler_norm _) (hBound (x+t*:v) v).
have hDown : -b <= NX v*a.
  rewrite mulN1r in hLeft.
  apply: (@elliptic_total_integral_le R R mu hm _ _ _ _ hLeft hRight)=> t.
  rewrite mulN1r mulrC.
  by apply: le_trans (ler_norm _) _; rewrite normrN; exact: hBound (x+t*:v) v.
rewrite -opprB normrN -/b ler_norml; apply/andP; split=> //.
by rewrite -lerN2 opprK.
Qed.
End SobolevMorreySegment.
