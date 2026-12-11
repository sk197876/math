(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151.
    The bounded Lipschitz multiplier and its actual partial are
    approximated by the same positive smoothing family, using
    Federer 4.1.2 and 2.9.9. *)
From mathcomp Require Import all_boot all_order all_algebra ssrnat
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates SphereIntegralParametric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample ScalarNormMetricCompleteness
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP
  NormClassOneDirectionalField NormClassZeroWhole NormRegularity
  NormClassZeroTotalMeasurable NormedCurveDerivativeUP
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  SubgraphDifferentiableAlmost NormDirectionalBoundedRepresentative
  ContinuousFieldLocalIntegrability LocallyIntegrableVectorFieldUP LocallyBoundedMeasurableFieldIntegrability
  SmoothingKernelSealed SmoothingDilationSealed SmoothingConvolutionUP
  SmoothingConvolutionExistence SmoothingLocalLipschitzInput
  SmoothingUniformNormBound SmoothingLipschitzError
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius
  ContinuousSmoothingSmoothness SmoothingLebesguePoint
  CurrentLipschitzLebesgueActionLebesguePoints
  ExtendedRealReciprocalBounds NormedPuncturedSequenceLimit
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  PartialFunctionBasic TotalScalarLpUP.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoefficientLipschitzSmoothing.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation SS := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation M f := (@is_measure_measurable_function R XT [the topologicalType of SS]
  Leb (total_scalar_function f)).
Local Notation phi := (@SmoothingKernel.value R m).
Local Notation hPhi := (@SmoothingKernel.laws R m).
Local Notation psi := (@SmoothingDilation.value R m phi).
Local Notation hPsi := (@SmoothingDilation.laws R m phi).
Local Notation step n := (((n.+1)%:R : R)^-1).

Local Lemma gt_7_18_positive_scale_sequence (g : R -> R^o) (a : R^o) :
  (forall eta : R, 0 < eta -> exists d : R, 0 < d /\
    forall e : R, 0 < e -> e < d -> `|g e-a| < eta) ->
  (fun n => (g (step n) : SS)) @ \oo --> (a : SS).
Proof.
move=> h; apply/cvg_ballP=> eta heta.
have [d [hd hE]] := h eta heta.
have [n hn] := positive_reciprocal_nat_small hd.
exists n=> // j hnj.
have hj : 0 < step j by rewrite invr_gt0 ltr0n.
have hLe : step j <= step n.
  rewrite lef_pV2.
  - by rewrite ler_nat -[n.+1]addn1 -[j.+1]addn1 leq_add2r.
  - change (0 < (j.+1%:R : R)); by rewrite ltr0n.
  - change (0 < (n.+1%:R : R)); by rewrite ltr0n.
have hSmall := hE _ hj (le_lt_trans hLe hn).
change (`|a-g (step j)| < eta).
by rewrite -[a-g (step j)]opprB normrN.
Qed.

Variable a : X -> R^o.
Variables B C : R.
Hypotheses (hB : 0 <= B) (hC : 0 <= C) (hBound : forall x, `|a x| <= B)
  (hLip : forall x y, `|a x-a y| <= C*NX (x-y)).
Variable i : 'I_m.
Local Notation v := (@coordinate_basis R m i).
Local Notation deriv D := (fun x : X => D x v).

Theorem gt_7_18_lipschitz_coefficient_smoothing :
  exists (b : X -> R^o) (aj : nat -> X -> R^o) (Dj : nat -> X -> Hom X R^o),
    M a /\ M b /\ (forall x, `|b x| <= C) /\
    (forall n, norm_class_all_orders GX GS setT (aj n) /\
      is_norm_class_one_field NX NS setT (aj n) (Dj n) /\
      M (aj n) /\ M (deriv (Dj n)) /\
      (forall x, `|aj n x| <= B) /\ (forall x, `|Dj n x v| <= C)) /\
    (forall x, (fun n => (aj n x : SS)) @ \oo --> (a x : SS)) /\
    measure_almost_everywhere Leb [set x : XT |
      exists D : Hom X R^o, has_norm_differential NX NS setT a x D /\
        b x = D v /\ (fun n => (Dj n x v : SS)) @ \oo --> (b x : SS)].
Proof.
have hMetric : @is_metric_lipschitz R XT SS setT a.
  exists (C+1); split; first by rewrite ltr_wpDl.
  split; first by rewrite addr_ge0 ?ler01.
  move=> x y _ _; rewrite !real_norm_metric_distanceE.
  apply: le_trans (hLip x y) _.
  have hLe : C <= C+1 by rewrite lerDl ler01.
  exact: (ler_wpM2r (real_seminorm_nonnegative GX.1 _) hLe).
have hLocal := metric_lipschitz_is_local hMetric.
have hContinuous := metric_local_lipschitz_continuous_whole hLocal.
have hClass := norm_continuous_whole_class_zero hContinuous.
have hAField := @continuous_field_locally_norm_integrable R m R^o NS GS a hClass.
have hDiff := @subgraph_differentiable_almost R m a hLocal.
have hDirectional : measure_almost_everywhere Leb [set x : XT |
    exists w : R^o, punctured_norm_limit NS (fun t => t^-1*:(a (x+t*:v)-a x)) w].
  apply: (@measure_almost_everywhere_mono R XT Leb hm _ _ _ hDiff)=> x [D hD].
  exists (D v).
  exact: (@norm_differential_directional_limit R X R^o NX NS GX GS setT a x D hD v).
have [b [hRep [hZero [hBnd [hb hBAE]]]]] :=
  @norm_directional_bounded_representative_exists R m R^o NS GS a C hC hLip v
    hContinuous hDirectional.
have hBC x : `|b x| <= C by have h := hBnd x; rewrite coordinate_basis_inner_norm mulr1 in h.
have hBField : @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb b.
  apply: (@locally_bounded_measurable_field_locally_integrable R m R^o NS GS b hb)=> K.
  by exists C; split=> // x _.
have hSep := @scalar_norm_separable R.
have hComplete := @scalar_norm_metric_complete R.
have hExists f (hF : @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb f) e :
    exists g : X -> R^o, 0 < e -> is_smoothing_convolution GS (psi e) f g.
  have [he|he] := pselect (0 < e).
  - have [g hg] := @smoothing_convolution_exists R m R^o NS GS hComplete hSep
      phi hPhi psi hPsi e he f hF.
    by exists g.
  by exists (fun _ => 0); move=> hp; contradiction.
have [g hG] := choice (hExists a hAField).
have [q hQ] := choice (hExists b hBField).
have hSmooth e (he : 0 < e) : norm_class_all_orders GX GS setT (g e).
  exact: (@continuous_smooth_convolution_smooth R m R^o NS GS hComplete
    a hClass (psi e) e (g e) (@smoothing_dilation_smooth R m phi hPhi psi hPsi e he)
    (@smoothing_dilation_zero_beyond_radius R m phi psi hPhi hPsi e he) (hG e he)).
have hn n : 0 < step n by rewrite invr_gt0 ltr0n.
have hDExists n : exists D, is_norm_class_one_field NX NS setT (g (step n)) D.
  exact: (norm_class_firstP GX GS _ _).1 (hSmooth _ (hn n) 1%N).
have [Dj hDj] := choice hDExists.
have hDjQ n x : Dj n x v = q (step n) x.
  have hActual := @norm_class_one_differential R X R^o NX NS setT _ _ (hDj n) x Logic.I.
  have hD := @norm_differential_directional_limit R X R^o NX NS GX GS
    setT (g (step n)) x _ hActual v.
  have hQDerivative := @smoothing_local_lipschitz_input_derivative R m R^o NS GS
    hComplete hSep phi hPhi psi hPsi (step n) (hn n) a b (g (step n)) (q (step n))
    hLocal v hRep hZero hBAE (hG _ (hn n)) (hQ _ (hn n)) x.
  exact: (punctured_norm_limit_unique GS hD hQDerivative).
have hMeas f : norm_class_zero NX NS setT f -> M f.
  exact: (@norm_class_zero_total_measurable R X R^o NX NS GX GS Leb hm
    (@euclidean_distribution_measure_open R m) f).
exists b, (fun n => g (step n)), Dj; split; first exact: hMeas hClass.
split; first exact: hb.
split=> //; split.
- move=> n; split; first exact: hSmooth _ (hn n).
  split; first exact: hDj n.
  split; first exact: hMeas (norm_class_one_zero (hDj n)).
  split.
  - exact: hMeas (@norm_class_one_directional_continuous R X R^o NX NS GX GS
      setT _ _ v (hDj n)).
  split.
  - exact: (@smoothing_uniform_norm_bound R m R^o NS GS phi hPhi psi hPsi
      (step n) a (g (step n)) B (hn n) (hG _ (hn n)) hBound).
  move=> x; rewrite hDjQ.
  exact: (@smoothing_uniform_norm_bound R m R^o NS GS phi hPhi psi hPsi
    (step n) b (q (step n)) C (hn n) (hQ _ (hn n)) hBC x).
split.
- move=> x; apply: (@gt_7_18_positive_scale_sequence (fun e => g e x) (a x))=> eta heta.
  have hC1 : 0 < C+1 := ltr_wpDl hC ltr01.
  exists (eta/(C+1)); split; first by rewrite divr_gt0.
  move=> e he hSmall.
  have hErr := @smoothing_lipschitz_error_bound R m R^o NS GS hComplete
    phi hPhi psi hPsi e a (g e) C he hC (hG e he) hLip x.
  apply: le_lt_trans hErr _.
  have hLe : C*e <= (C+1)*e by rewrite ler_pM2r // lerDl.
  apply: le_lt_trans hLe _.
  by rewrite mulrC -ltr_pdivlMr.
have [K [hKc hKd]] := hSep.
have hLebesgue := @current_lipschitz_lebesgue_action_bounded_lebesgue_points
  R m R^o NS GS K b C hKc hKd hb hBC.
have hBoth := @measure_almost_everywhere_and R XT Leb hm _ _ hDiff hLebesgue.
apply: (@measure_almost_everywhere_mono R XT Leb hm _ _ _ hBoth)=> x [[D hD] hPoint].
exists D; split=> //; split.
- exact: (hRep x (D v) (@norm_differential_directional_limit R X R^o NX NS GX GS setT a x D hD v)).
have hE : (fun n => (Dj n x v : SS)) = (fun n => (q (step n) x : SS)).
  by apply: funext=> n; rewrite hDjQ.
rewrite hE; apply: (@gt_7_18_positive_scale_sequence (fun e => q e x) (b x)).
exact: (@smoothing_at_centered_lebesgue_point R m R^o NS GS hSep
  phi hPhi psi hPsi b hBField q hQ x hPoint).
Qed.
End CoefficientLipschitzSmoothing.
