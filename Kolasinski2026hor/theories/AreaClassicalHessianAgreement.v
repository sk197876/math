(** MK2, Lemma 7.6. On the half ball, Menne's weak Hessian
    coordinates coincide almost everywhere with the classical partials. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormClassOneUP NormDifferentialUP DifferenceQuotientBasics
  EuclideanLebesgueDimensions InnerNormedTopology FiniteCoordinates EuclideanCoordinateMetric
  EuclideanBallVolume EuclideanDistributionMeasureContext NormClassZeroTopology NormOpenPreimage NormClassOneRestriction
  InnerNormInequalities AdmissibleDeformationRectifiableRestriction
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasureLpAlmostEquality MeasurableFunctionUP MeasurableAlmostModification
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification PotentialMorreyLocal SobolevClassicalGradient
  SobolevLocalIntegrability SobolevClassicalDerivative SobolevDerivativeUniqueness.
From Giusti2003 Require Import BoundaryWeakDerivativeAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ClassicalHessianAgreement.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variables (a : T) (s p : R) (O : set X).
Hypothesis hO : forall z, O z -> norm_domain_interior NX O z.
Local Notation B := [set x : T | NX (x-a) < s].
Local Notation K := [set x : XT | NX (x-a) <= s].
Local Notation hB := (@gt_ball_norm_domain_interior R m a s).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation W j := (has_weak_derivative hB (gt_one_coordinate_multiindex j)).
Local Notation AE f g := (measure_almost_everywhere mu [set x : T | f x=g x]).

Theorem mk2_7_6_classical_hessian_coordinate_agreement
    (f F : X -> R^o) (Df : X -> Hom X R^o) (w : 'I_m -> X -> R^o) :
  (0 < m)%N -> m%:R < p -> 0 < s -> K `<=` O ->
  is_norm_class_one_field NX NS O f Df ->
  L F -> AE F f -> (forall j, L (w j) /\ W j F (w j)) ->
  L f /\ forall j, L (fun x => Df x (e j)) /\ AE (fun x => Df x (e j)) (w j).
Proof.
move=> hm0 hmP hs hKO hF hL hAE hw.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have hBO : B `<=` O by move=> x hx; exact: hKO _ (ltW hx).
have hMu := @gt_ball_lebesgue_measurable R m a s.
pose mass := @euclidean_unit_ball_volume R m*s^+m.
have hm0' : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hs)).
have hmE : mu setT=mass%:E.
  rewrite /measure_restrict setIT.
  have ez : B = [set z : T | `|z-a| < s] by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite ez euclidean_ball_measure.
have hEq := (@measure_almost_equal_total R T R mu F f).2 hAE.
have hLf : L f := (@total_scalar_lp_finite_equivalence R T mu hm p f).2
  (@measure_lp_function_almost_equal R T R^o NS GS mu hm p _ _
    ((@total_scalar_lp_finite_equivalence R T mu hm p F).1 hL) hEq).
split; first exact hLf.
have hDf := (@gt_7_17_local_class_one_ball_oscillation R m p s a O hO f Df hm0 hmP hs hKO hF).1.
move=> j.
pose g x := Df x (e j).
have hGM : is_measure_measurable_function mu (total_scalar_function g).
  have h0 : norm_class_zero NX NS O g.
    move=> x hx; split; first exact (hO hx).
    move=> eps hE.
    have hHalf : 0 < eps/2 by rewrite divr_gt0 ?ltr0n.
    have [d [hd hB0]] := norm_class_one_continuity hF hx hHalf.
    exists d; split; first exact hd.
    move=> y hy hy0.
    have h := hB0 y hy hy0 (e j).
    rewrite -(scaleN1r (Df x)) hom_addE hom_scaleE scaleN1r euclidean_coordinate_unit_norm mulr1 in h.
    have hEps : eps/2 < eps by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
    exact (le_lt_trans h hEps).
  constructor.
  - rewrite /total_scalar_function partial_function_total_domain; exact: measure_almost_everywhere_true hm.
  move=> A hA.
  rewrite /total_scalar_function partial_function_total_preimage.
  pose P := [set x : XT | O x /\ A (g x)].
  have hP := @norm_class_zero_open_preimage R X R^o NX NS GX GS O A g h0 hA.
  have hPM := @measure_restrict_measurable R T Leb B P (@euclidean_distribution_measure_open R m P hP).
  have hNull : mu (~` B) = 0%E := @measure_restrict_almost_everywhere_set R T Leb hLeb B.
  apply: (@measurable_set_null_modification R T mu hm P _ (~` B) hNull _ hPM)=> x hx.
  have hb : B x by case: (pselect (B x))=> // h; exfalso; exact (hx h).
  by split=> [h|h]; [exact h.2|split; [exact: hBO|exact h]].
have hLocal x : `|g x| <= `|NX (@gt_classical_gradient R m Df x)|.
  rewrite (ger0_norm (inner_norm_nonnegative hX (@gt_classical_gradient R m Df x))).
  have eG : g x=(@gt_classical_gradient R m Df x) j by rewrite /g /gt_classical_gradient ffunE.
  rewrite eG.
  exact (@euclidean_coordinate_norm_bound R m j (@gt_classical_gradient R m Df x)).
have hG : L g := @total_scalar_lp_domination R T mu hm p%:E _ _ hDf hGM hLocal.
split; first exact hG.
have hC1 := norm_class_one_field_open_restriction hBO hB hF.
have hLoc z := @gt_7_22_lp_locally_integrable R m B p mass z hp hm0' hmE.
have hd := @gt_7_22_classical_first_weak_derivative R m B hB f Df j hC1 (hLoc f hLf) (hLoc g hG).
have hRefl : AE (w j) (w j).
  apply: (@measure_almost_everywhere_mono R T mu hm setT _ _ (measure_almost_everywhere_true hm)).
  by move=> x _.
have hw' := @giusti_10_3_weak_derivative_almost_agreement R m B hB hMu
  1%N (gt_one_coordinate_multiindex j) F f (w j) (w j) (hw j).2 hAE hRefl.
exact: (@gt_7_22_weak_derivative_unique_lp R m 1%N B hB hMu p mass
  (gt_one_coordinate_multiindex j) f g (w j) hp hm0' hmE hd hw' hG (hw j).1).
Qed.
End ClassicalHessianAgreement.
