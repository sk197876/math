(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    The actual ball mean and classical gradient give the potential
    comparison of Lemma 7.16. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanBallVolume InnerNorm InnerMetric InnerNormedTopology InnerNormInequalities
  MetricClosedBalls HilbertFormCompactness RealMetricBackground RealNormUP NormMetric NormMetricContinuity LocalUniquenessExample Hom NormClassOneUP
  TopologicalBorel BorelFunctionUP BorelFunctionBasic TopologicalProductMaps
  BorelFiniteRealProduct BorelRegularRestriction EuclideanLebesgueHaar
  ProductMeasure ProductBorelRegularity MeasureUP MeasureRestriction MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealNormed MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  ConjugateExponents RealPower TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialGradientLength SobolevClassicalGradient
  PotentialRadialMeasurability PotentialFubiniBounds PotentialMeanEstimate
  PotentialBallMoments PotentialBoundedMoments PotentialKernelPower PotentialPowerBorel PoincareNorm.
From GT2001 Require Import PotentialMeanPoincareLone PotentialMeanPoincareLp.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanPoincareBall.
Variables (R : realType) (n : nat) (p r : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Local Notation TM := [the topologicalType of (T*T)%type].
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation v := (omega * r^+n).
Variable c : T.
Local Notation U := [set y : T | N (y-c) < r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation q := (finite_conjugate_exponent p).
Local Notation K x y := (real_power (N (x-y)) (1-n%:R)).
Local Notation L f := (total_scalar_lp mu p%:E f).
Local Notation norm f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation pow t := (real_power `|t| p).
Variable u : T -> R^o.
Variable D : T -> Hom T R^o.
Local Notation f := (fun y : T => N (@gt_classical_gradient R n D y)).
Local Notation g a := (fun x : T => u x-a/v).

(** Source for [gt_7_45_class_one_ball_mean_poincare]: GT, (7.45).
    The Lebesgue integral of u defines the mean on the original ball. *)
Theorem gt_7_45_class_one_ball_mean_poincare :
  (0 < n)%N -> 1 <= p -> 0 < r ->
  is_norm_class_one_field N NS setT u D ->
  exists a : R, Int u a /\ L (g a) /\ L f /\ norm (g a) <= (2:R)^+n*r*norm f.
Proof.
move=> hn hp hr hD.
have hU : borel_set U.
  have e : U = [set y : T | mdist c y < r].
    by apply/seteqP; split=> z /=; rewrite inner_metric_distanceE -opprB inner_normN.
  by rewrite e; apply: open_borel_set; exact: metric_open_ball_open.
have hVol : Leb U = v%:E.
  have e : U = [set y : T | `|y-c| < r].
    by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
have hMass : mu setT = v%:E by rewrite /measure_restrict setIT.
have hv : 0 < v by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
have hUM := euclidean_borel_measurable hU.
have hReg := @borel_regular_restrict_borel R T Leb hLeb (@euclidean_lebesgue_borel_regular R n) U hU.
have hAE := @measure_restrict_almost_everywhere_set R T Leb hLeb U.
have [A [_ hBoundU]] := @gt_7_17_value_bound R n u D hD c r.
have hUB : measure_almost_everywhere mu [set z | `|u z| <= A].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> z hz.
  exact: hBoundU z (ltW hz).
have hUBorel := @gt_7_17_value_borel R n u D hD.
have hUMeas := @gt_7_14_borel_integrand R T mu hm hReg u hUBorel.
have [a hA] := @gt_finite_real_integral_of_bound R T mu hm u v A hMass hUMeas hUB.
have [B [_ hB]] := @gt_7_17_gradient_length_bound_on_ball R n u D hD c r.
have hFB := @gt_7_14_gradient_length_borel R n D u hD.
have hF0 z : 0 <= f z := inner_norm_nonnegative hX _.
have hGood : measure_almost_everywhere mu [set z | `|f z| <= B].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> z hz.
  change (`|f z| <= B).
  by rewrite (ger0_norm (hF0 z)); exact: hB z (ltW hz).
have [b [hF _]] := @gt_7_44_borel_essentially_bounded_moment R T mu hm hReg v p hMass hp f B hFB hGood.
have hSubC : continuous (fun z : M => (z-a/v : M)).
  change (continuous (fun z : R^o => z-a/v)).
  move=> z.
  apply: (@continuousB R R^o R^o (fun t=>t) (fun _=>a/v) z); first exact: cvg_id.
  exact: cst_continuous.
have hGB : @is_borel_function T M (g a) :=
  borel_function_composition hUBorel (continuous_borel_function hSubC).
have hAbsC : continuous (fun z : M => (`|z| : M)).
  move=> z.
  exact: (continuous_comp (@scalar_line_to_norm_continuous R z)
    (@real_norm_metric_norm_continuous R R^o NS (scalar_absolute_value_norm R) z)).
have hAbs := @borel_function_composition T M M (g a)
  (fun z=> (`|z| : M)) hGB (continuous_borel_function hAbsC).
have hPow := @gt_7_12_power_borel R T (fun x => (`|g a x| : M)) hAbs
  (fun _ => normr_ge0 _) p.
have hGBM := @real_integrand_measurable_scalar_norm R T mu hm (g a)
  (@gt_7_14_borel_integrand R T mu hm hReg _ hGB).
have hFBM := @real_integrand_measurable_scalar_norm R T mu hm f
  (@gt_7_14_borel_integrand R T mu hm hReg _ hFB).
have [bases hBase] := @euclidean_countable_open_base R n.
have hProduct := @product_measure_borel_regular R T T mu mu hm hm bases bases hBase hBase hReg hReg.
have hJoint (F : T -> M) (hFB' : is_borel_function F) :
    is_measure_measurable_function (product_measure hm hm)
      (real_total_integrand (fun z : T*T => F z.2 * K z.1 z.2)).
  apply: (@gt_7_14_borel_integrand R TM _ (product_measure_is_measure hm hm) hProduct).
  apply: borel_finite_real_product; last exact: (@gt_7_12_order_one_kernel_borel R n).
  exact: (@borel_function_composition TM T M (fun z : T*T => z.2) _
    (continuous_borel_function (@second_projection_continuous T T)) hFB').
have hCompare x j : U x ->
    is_measure_subset_integral Leb U (real_total_integrand (fun y => f y*K x y)) j%:E ->
    `|g a x| <= ((2*r)^+n/(n%:R*v))*j.
  move=> hx hj.
  have hEq : (fun y : T => f y*K x y) = (fun y : T => f y*K y x).
    by apply: funext=> y; rewrite -[x-y]opprB inner_normN.
  rewrite hEq in hj.
  exact: (@gt_7_16_ball_mean_potential R n x c r u D f v a j B hn hr hv hU hx hD hFB hF0
    (fun z hz => hB z (ltW hz)) (fun y z _ => @gt_7_14_gradient_length_bound R n D y z) hMass hA hj).
have hRho : 0 <= (2:R)^+n*r := mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ltW hr).
exists a; split; first exact hA.
have hMoment : exists d, Int (fun x => pow (g a x)) d /\
    0 <= d <= real_power ((2:R)^+n*r) p*b.
  case: (ltP (1:R) p)=> hp'; last first.
  - have ep : p = 1 by apply/eqP; rewrite eq_le hp hp'.
    subst p.
    have eG : (fun x => real_power `|g a x| 1) = (fun x => `|g a x|).
      by apply: funext=> x; rewrite real_power_one_exponent ?normr_ge0.
    have eF : (fun x => real_power `|f x| 1) = f.
      by apply: funext=> x; rewrite real_power_one_exponent ?normr_ge0 // ger0_norm.
    rewrite eF in hF.
    rewrite eG real_power_one_exponent //.
    exact: (@gt_7_45_mean_lone_from_potential R n c r (g a) f b hn hr hUM hVol hF0 hF
      (hJoint f hFB) (@gt_7_14_borel_integrand R T mu hm hReg _ hAbs) hCompare).
  have hFP : @is_borel_function T M (fun x=> (pow (f x) : M)).
    have eF : (fun x : T => (pow (f x) : M)) = (fun x : T => (real_power (f x) p : M)).
      by apply: funext=> x; rewrite ger0_norm ?hF0.
    rewrite eF; exact: (@gt_7_12_power_borel R T f hFB hF0 p).
  apply: (@gt_7_45_mean_lp_from_potential R n c r p f (g a) b hn hr hp' hUM hVol hF
    (hJoint (fun x => (pow (f x) : M)) hFP) (@gt_7_14_borel_integrand R T mu hm hReg _ hPow) hCompare).
  - move=> x _; apply: (@real_integrand_measurable_scalar_norm R T mu hm).
    exact: (@gt_7_14_borel_integrand R T mu hm hReg _ (@gt_7_12_order_one_kernel_section_power R n x q^-1)).
  move=> x _; apply: (@real_integrand_measurable_scalar_norm R T mu hm).
  apply: (@gt_7_14_borel_integrand R T mu hm hReg).
  exact: (@borel_finite_real_product R T _ _ (@gt_7_12_order_one_kernel_section_power R n x p^-1) hFB).
have [d [hd /andP [_ hBnd]]] := hMoment.
exact: (@gt_7_44_norm_of_power_bound R T mu hm p hp ((2:R)^+n*r)
  (g a) f b d hRho hGBM hFBM hF hd hBnd).
Qed.
End MeanPoincareBall.
