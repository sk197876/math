(** Giusti (2003), Theorem 3.7, p. 92, equation (3.14), p > 1.
    Apply the exponent-one theorem to |u|^(r+1), with Giusti's
    choice r = m(p-1)/(m-p). Use Hölder and cancel the lower
    power of the resulting Sobolev norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueHaar EuclideanDistributionMeasureContext NormMetricScaleContinuity NormMetricContinuity InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom EllipticScalarGradient NormDifferentialUP
  NormClassOneUP NormClassOneDirectionalField NormClassZeroTopology SmoothCompactSet
  CompactSupportFunctionUP RealMetricBackground LocalUniquenessExample RealPower ConjugateExponents
  MeasureUP MeasurableFunctionUP MeasureIntegralUP MeasureIntegralUniqueness BorelRegularMeasureUP BorelFunctionBasic
  SobolevTaylorMeasurability SummableRealFunctionUP SummableRealArithmetic RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import SobolevMorreyActualGradient SobolevGagliardo SobolevSubcriticalLoneTheorem
  SobolevAbsolutePower SobolevAbsolutePowerComposition SobolevSubcriticalHolder SobolevCriticalExponents.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevSubcriticalTheorem.
Variables (R : realType) (n : nat).
Local Notation m := (n.+2).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation RT := (real_line_metric R).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation K := (@compactly_supported_continuous_functions R E).
Local Notation M f := (@is_measure_measurable_function R E ST Leb (total_scalar_function f)).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation L p f := (total_scalar_lp Leb p%:E f).
Local Notation Norm p f := (finite_total_scalar_lp_norm Leb p%:E f).
Variables (u : X -> R^o) (D : X -> H) (C : set E) (p : R).
Hypotheses (hU : is_norm_class_one_field NX NS setT u D) (hC : compact C) (hOff : forall x, ~ C x -> u x=0)
  (hp : 1 < p) (hpm : p < m%:R).
Local Notation r := ((m%:R : R)*(p-1)/(m%:R-p)).
Local Notation pStar := ((m%:R : R) * p / (m%:R - p)).
Local Notation q := (finite_conjugate_exponent p).
Local Notation p1 := ((m%:R : R)/(n.+1)%:R).
Local Notation g := (fun x => NH (D x)).

Theorem giusti_3_7_compact_subcritical : L p g /\ L pStar u /\ Norm pStar u <= (r+1)*Norm p g.
Proof.
have [hr [eQ eP]] := @giusti_3_7_critical_exponents R m p hp hpm.
have eS : (m%:R : R)-1 = (n.+1)%:R by rewrite -natr1 addrK.
rewrite eS in eP.
have hr1 : 1 < r+1 by rewrite ltrDr.
have hr0 : 0 < r+1 := lt_trans ltr01 hr1.
have hP1 : 1 < p1 by rewrite ltr_pdivlMr ?ltr0n // mul1r ltr_nat.
have hP10 := lt_trans (@ltr01 R) hP1.
have hStar : 1 < pStar.
  rewrite -eP; apply: lt_trans hP1 _.
  by rewrite -{1}[p1]mul1r (ltr_pM2r hP10).
have hStar0 := lt_trans (@ltr01 R) hStar.
have hp0 := lt_trans (@ltr01 R) hp.
have hClosed : closed C := compact_closed (@metric_hausdorff R E) hC.
have hC0 := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hC.
change (compact ((fun x : X => (x:XT)) @` C)) in hC0; rewrite image_id in hC0.
pose C0 := @Build_smooth_compact_set R X NX GX setT C (fun _ _ => Logic.I) hC0.
have hDOff := @norm_differential_zero_off_compact R X R^o NX NS GX GS C0 u D hOff
  (fun x => @norm_class_one_differential R X R^o NX NS setT u D hU x Logic.I).
have hCont (f : X -> R^o) : norm_class_zero NX NS setT f -> continuous (f : E -> RT).
  move=> hF x; exact: (continuous_comp
    (continuous_comp (@euclidean_distribution_inner_to_norm R m x)
      (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT f x hF Logic.I))
    (@scalar_norm_to_line_continuous R (f x))).
have hMeas (f : X -> R) (hf : continuous (f : E -> RT)) : M f.
  exact: (@sobolev_borel_scalar_norm_measurable R E Leb hLeb
    (@borel_regular_borel_measurable R E Leb hLeb (@euclidean_lebesgue_borel_regular R m)) f
    (continuous_borel_function hf)).
have hUC := hCont u (norm_class_one_zero hU).
have huK : K (fun x => `|u x|).
  split.
  - have hAbs : continuous (fun z : RT => (`|z| : RT)).
      apply: (@metric_fixed_lipschitz_continuous R RT RT _ 1 ler01)=> x y.
      rewrite !real_line_metric_distanceE mul1r.
      exact: (@real_norm_change_bound R R^o NS GS x y).
    move=> x.
    exact: (@continuous_comp E RT RT u (fun z => (`|z| : RT)) x (hUC x) (hAbs (u x))).
  apply: (@real_function_compact_support_in_closed_set R E _ C hC hClosed)=> x hx.
  by rewrite (@hOff x hx) normr0.
have [hG [hg0 _]] := @giusti_3_8_actual_gradient_length R m u D hU.
have hGK : K g.
  split; first exact: hCont _ hG.
  apply: (@real_function_compact_support_in_closed_set R E _ C hC hClosed)=> x hx.
  by rewrite (hDOff x hx) inner_norm0.
pose up x := real_power `|u x| pStar.
pose gp x := real_power (g x) p.
pose a := @euclidean_lebesgue_integral R m up.
pose b := @euclidean_lebesgue_integral R m gp.
have ha : Int up a.
  apply: euclidean_lebesgue_integral_represents.
  exact: (@giusti_3_3_compact_positive_power R E _ _ huK (fun x => normr_ge0 _) hStar0).
have hb : Int gp b.
  apply: euclidean_lebesgue_integral_represents.
  exact: (@giusti_3_3_compact_positive_power R E _ _ hGK hg0 hp0).
have ha0 : 0 <= a.
  by move: (@total_integral_nonnegative R E Leb _ _ hLeb (fun x => real_power_nonnegative _ _) ha); rewrite lee_fin.
have hb0 : 0 <= b.
  by move: (@total_integral_nonnegative R E Leb _ _ hLeb (fun x => real_power_nonnegative _ _) hb); rewrite lee_fin.
have eg : (fun x => real_power `|g x| p) = gp by apply: funext=> x; rewrite (ger0_norm (hg0 x)).
have [hLU hNormU] := @gt_scalar_lp_of_power R E Leb hLeb pStar u a (ltW hStar) ha0 (hMeas u hUC) ha.
have [hLG hNormG] := @gt_scalar_lp_of_power R E Leb hLeb p g b (ltW hp) hb0 (hMeas g hGK.1) ltac:(by rewrite eg).
pose v x := @giusti_3_7_absolute_power R r (u x).
have [Dv [hV heV]] := @giusti_3_7_absolute_power_composition R m u D r hU hr.
have hvOff x : ~ C x -> v x=0.
  by move=> hx; rewrite /v /giusti_3_7_absolute_power (@hOff x hx) normr0 real_power_zero_base ?gt_eqF.
have [d [hDI [_ hLone]]] := @giusti_3_7_compact_subcritical_lone R n v Dv C hV hC hvOff.
have [w [hW hHolder]] := @giusti_3_7_critical_holder R E Leb hLeb p r u g hp hr a b (hMeas u hUC) (hMeas g hGK.1) hg0
  ltac:(by rewrite eQ) hb.
have ed : d=(r+1)*w.
  have hI := @real_total_integral_scale R E Leb hLeb _ _ (r+1) hW.
  have eF : (fun x => (r+1)*(real_power `|u x| r*g x)) = fun x => NH (Dv x).
    by apply: funext=> x; rewrite heV.
  rewrite eF in hI.
  exact: EFin_inj (measure_integral_unique hDI hI).
have eVP : (fun x => real_power `|v x| p1) = up.
  apply: funext=> x.
  by rewrite /v /giusti_3_7_absolute_power (ger0_norm (real_power_nonnegative _ _))
    real_power_positive_iterate ?normr_ge0 // eP.
have [hLV hNormV] := @gt_scalar_lp_of_power R E Leb hLeb p1 v a (ltW hP1) ha0
  (hMeas v (hCont v (norm_class_one_zero hV))) ltac:(by rewrite eVP).
have eR : pStar^-1*(r+1)=p1^-1.
  have hrNZ : r+1 != 0 by rewrite gt_eqF.
  have e : (r+1)^-1 * p1^-1 * (r+1) = ((r+1)^-1 * (r+1)) * p1^-1 by ring.
  by rewrite -eP invfM e mulVf // mul1r.
have eNorm : real_power (Norm pStar u) (r+1) = Norm p1 v.
  by rewrite hNormU hNormV real_power_positive_iterate ?ha0 ?invr_gt0 // eR.
have hU0 : 0 <= Norm pStar u by rewrite hNormU real_power_nonnegative.
have hG0 : 0 <= Norm p g by rewrite hNormG real_power_nonnegative.
split=> //; split=> //.
have h := @giusti_3_7_cancel_critical_power R (Norm pStar u) (Norm p g) 1 r hU0 hG0 ler01 hr.
rewrite mul1r in h; apply: h.
rewrite eNorm.
apply: le_trans hLone _.
rewrite ed hNormU hNormG -eQ.
have hB := @ler_wpM2l R (r+1) (ltW hr0) _ _ hHolder.
by rewrite mulrA in hB.
Qed.
End SobolevSubcriticalTheorem.
