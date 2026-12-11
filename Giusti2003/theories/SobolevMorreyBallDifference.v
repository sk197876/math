(** Giusti (2003), Theorem 3.8, p. 93. Apply the estimate for
    the integrated gradient to the actual differences from the centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  InnerNormedTopology EuclideanDistributionMeasureContext HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormClassZeroTopology NormMetricContinuity Hom EuclideanBallVolume ClassOneWeakHarmonic MeasureUP
  MeasureRestriction MeasureIntegralUP MeasurableFunctionUP MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralComparison MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality RadialHolderExtensionPolar
  SummableRealFunctionUP SummableRealArithmetic EllipticGradientTestBound BorelFunctionUP BorelFunctionBasic
  BorelRegularMeasureUP BorelRegularRestriction TopologicalBorel SobolevTaylorMeasurability SobolevTaylorTimeIntegral SobolevTaylorSegment
  LebesgueScalarMeasure RealMetricBackground AffineDilation RealPower LpConjugatePair ConjugateExponents CoveringFamilyUP MetricClosedBalls LocalUniquenessExample NormMetricScaleContinuity TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialBallMoments PotentialFubiniBounds.
From Giusti2003 Require Import SobolevMorreySegment SobolevMorreyIntegratedGradient.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyBallDifference.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation B := (@sobolev_taylor_time_domain R).
Local Notation nu := (measure_restrict L1 B).
Local Notation hn := (measure_restrict_is_measure hL1 B).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variable p : R.
Hypotheses (hp : 1 < p) (hmp : m%:R < p).
Local Notation q := (finite_conjugate_exponent p).
Variable u : E -> R^o.
Variable D : E -> Hom X R^o.
Variable g : E -> R^o.
Hypotheses (hU : is_norm_class_one_field NX NS setT u D)
  (hG : norm_class_zero NX NS setT g) (hg : total_scalar_lp Leb p%:E g)
  (hNonnegative : forall y, 0 <= g y) (hGrad : forall y w, `|D y w| <= g y*NX w).

Theorem giusti_3_8_ball_difference_integral (x : E) d : 0 < d ->
  let A := metric_open_ball x d in let mu := measure_restrict Leb A in
  let C := (d*(real_power (omega*d^+m) q^-1*finite_total_scalar_lp_norm Leb p%:E g)) in
  exists a, is_measure_integral mu (real_total_integrand (fun z => `|u x-u z|)) a%:E /\
    a <= C/(1-m%:R/p).
Proof.
move=> hd A mu C.
have hGc : continuous (g : E -> RT).
  move=> z; exact: (continuous_comp
    (continuous_comp (@euclidean_distribution_inner_to_norm R m z)
      (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT g z hG Logic.I))
    (@scalar_norm_to_line_continuous R (g z))).
have [rem [b [hVert [hB /andP[_ hBnd]]]]] := @giusti_3_8_integrated_segment_gradient R m p hp hmp
  x d hd g hg (continuous_borel_function hGc) hGc hNonnegative.
have hm := measure_restrict_is_measure hLeb A.
have hAE := @measure_restrict_almost_everywhere_set R E Leb hLeb A.
have hUc : continuous (u : E -> RT).
  move=> z; exact: (continuous_comp
    (continuous_comp (@euclidean_distribution_inner_to_norm R m z)
      (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT u z (norm_class_one_zero hU) Logic.I))
    (@scalar_norm_to_line_continuous R (u z))).
have hDiff0 : continuous (fun z : E => (u x-u z : RT)).
  move=> z; exact: (@continuousB R R^o E (fun _ => u x) u z (@cst_continuous E RT (u x) z) (hUc z)).
have hAbs : continuous (fun t : RT => (Num.norm t : RT)).
  apply: (@metric_fixed_lipschitz_continuous R RT RT _ 1 ler01)=> a s.
  rewrite !real_line_metric_distanceE mul1r.
  exact: (@real_norm_change_bound R R^o _ GS a s).
have hAB : borel_set A := open_borel_set (metric_open_ball_open x d).
have hReg := @borel_regular_restrict_borel R E Leb hLeb (@euclidean_lebesgue_borel_regular R m) A hAB.
have hDiff : is_measure_measurable_function mu (real_total_integrand (fun z => `|u x-u z|)).
  apply: (@sobolev_borel_scalar_integrand_measurable R E mu hm (borel_regular_borel_measurable hm hReg)).
  apply: continuous_borel_function=> z.
  exact: (continuous_comp (hDiff0 z) (hAbs (u x-u z))).
have [M [hM hUb]] := @gt_7_17_value_bound R m u D hU x d.
have hMass : mu setT=(omega*d^+m)%:E.
  by rewrite /mu /measure_restrict setIT; exact: (@elliptic_open_ball_measure R m x d hd).
have hDiffBound : measure_almost_everywhere mu [set z | Num.norm (Num.norm (u x-u z)) <= `|u x|+M].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> z hz.
  have hDist : NX (z-x) < d by move: hz; rewrite /A /metric_open_ball /= metric_sym inner_metric_distanceE.
  change (Num.norm (Num.norm (u x-u z)) <= `|u x|+M).
  by rewrite (ger0_norm (normr_ge0 (u x-u z)));
    apply: le_trans (ler_normB _ _) _; exact: lerD (lexx _) (hUb z (ltW hDist)).
have [a hA] := @gt_finite_real_integral_of_bound R E mu hm _ (omega*d^+m) (`|u x|+M) hMass hDiff hDiffBound.
exists a; split=> //.
apply: le_trans _ hBnd.
rewrite -lee_fin.
apply: (@measure_integral_monotone R E mu hm _ _ _ _ hA hB).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> z hz.
have [c [hc hSeg]] := @giusti_3_8_segment_gradient_bound R m u D g hU hG hGrad z x.
have hNc : 0 <= c.
  have h := @total_integral_nonnegative R R nu _ _ hn (fun t => hNonnegative (z+t*:(x-z))) hc.
  by rewrite lee_fin in h.
have hDist : NX (x-z) < d by move: hz; rewrite /A /metric_open_ball /= inner_metric_distanceE.
have hBl := @real_total_integral_scale R R nu hn _ _ d hc.
have hr := hVert z hz.
have hZ : is_measure_integral nu
    (real_total_integrand (fun t => if pselect (B t) then d*g (@affine_dilation R X x (1-t) z) else 0))
    (d*c)%:E.
  apply: (@measure_integral_almost_equal R R nu hn _ _ _ hBl).
  apply: (@measure_almost_everywhere_mono R R nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R R L1 hL1 B))=> t ht.
  exists (d*g (z+t*:(x-z)))%:E; rewrite !real_total_integrand_graph; split=> //.
  case: (pselect (B t))=> hBt; last by case: (hBt ht).
  by rewrite sobolev_affine_segment_direction.
have e := EFin_inj (measure_integral_unique hZ hr).
exists (`|u x-u z|)%:E,(rem z)%:E; split; first by rewrite real_total_integrand_graph.
split; first by rewrite real_total_integrand_graph.
rewrite lee_fin -e -opprB normrN.
exact: le_trans hSeg (@ler_wpM2r R c hNc _ _ (ltW hDist)).
Qed.
End SobolevMorreyBallDifference.
