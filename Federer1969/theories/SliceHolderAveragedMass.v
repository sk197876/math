(** Federer (1969), 4.3.10, p. 447: average the pushed
    mass of the moving closed balls over the middle ball
    for each strictly positive time. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm RealNormUP NormMetric EuclideanNormClosedBalls MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume RealPower
  TopologicalBorel MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic BorelRegularMeasureUP
  CountablyMeasurableUP MeasureIntegralUP MeasureSubsetIntegral MeasureSubsetConstantIntegral
  MeasureIntegralComparison MeasureIntegralGraphEquivalence
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialZeroExtension PartialExtendedOrderLoci
  SliceHolderConvolution SliceHolderAffineIntegral SliceHolderTimeIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderAveragedMass.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation B y r := (@metric_closed_ball R [the metricType R of E] y r).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Variable mu : set E -> \bar R.
Hypothesis hMu : is_measure mu.
Hypothesis hReg : is_borel_regular_measure mu.
Hypothesis hCount : measure_countably_measurable mu setT.
Variable V : set E.
Variables gamma delta : R.
Hypothesis hGamma : 0 <= gamma.
Hypothesis hGrowth : forall y s, 0 < s -> B y s `<=` V ->
  (mu (B y s) <= (alpha * gamma * real_power s (n%:R-1+delta))%:E)%E.

(** Source for [slice_holder_translation_ball]: the translated
    closed-ball section in the proof of Federer 4.3.10, p. 447. *)
Local Lemma slice_holder_translation_ball (c y : E) r :
  [set z : E | B c r (z-y)] = B (c+y) r.
Proof.
apply/seteqP; split=> z.
- change (is_true (mdist c (z-y) <= r) -> is_true (mdist (c+y) z <= r)).
  by rewrite !inner_metric_distanceE opprB addrA.
- change (is_true (mdist (c+y) z <= r) -> is_true (mdist c (z-y) <= r)).
  by rewrite !inner_metric_distanceE opprB addrA.
Qed.

(** Source for [slice_holder_averaged_mass]: the inner two integrals
    in the second estimate of Federer 4.3.10, p. 447, with time fixed.
    Fubini gives the same translated balls as the density calculation;
    affine substitution supplies the printed factor t^-n. *)
Lemma slice_holder_averaged_mass (a c : E) (r rho t : R) :
  0 < r -> 0 < rho -> 0 < t ->
  (forall y, B 0 rho y -> B (a+y+t*:(c-a)) (t*r) `<=` V) ->
  exists I : \bar R, is_measure_subset_integral Leb (B c r)
    (partial_function_total (fun z : E => mu (B (a+t*:(z-a)) rho))) I /\
    (I <= (alpha^+2 * gamma * rho^+n * real_power r (n%:R-1+delta)
      * real_power t (delta-1))%:E)%E.
Proof.
move=> hr hRho ht hWindow.
pose c' := a+t*:(c-a).
pose A := B c' (t*r).
pose D := B 0 rho.
have hA : @borel_set E A := @closed_borel_set E _ (@metric_closed_ball_closed R E c' (t*r)).
have hD : @borel_set E D := @closed_borel_set E _ (@metric_closed_ball_closed R E 0 rho).
have [J [hJ hJ']] := @slice_holder_convolution_exchange R n mu hMu hReg hCount A D hA hD.
pose F (w : E) := mu (B w rho).
have hJF : is_measure_subset_integral Leb A (partial_function_total F) J.
  have he : (fun y : E => mu [set z : E | D (z-y)]) = F.
    by apply: funext=> y; rewrite /F /D slice_holder_translation_ball add0r.
  by rewrite -he.
pose C := alpha * gamma * real_power (t*r) (n%:R-1+delta).
have hC : 0 <= C.
  by rewrite /C !mulr_ge0 // ?real_power_nonnegative ?ltW //; exact: (euclidean_unit_ball_volumeE R n).2.
have hDmeas := borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R n) hD.
have hC0 : (0 <= C%:E)%E by rewrite lee_fin.
have hcInt := @measure_nonnegative_constant_subset_integral R E Leb D C%:E
  hLeb hDmeas hC0.
have hJbound : (J <= C%:E * Leb D)%E.
  apply: (measure_integral_monotone hLeb hJ' hcInt).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> y _.
  case: (pselect (D y))=> hy.
  - exists (mu [set z : E | A (z-y)]), C%:E; split.
    + by apply/partial_function_zero_extension_on.
    + split; first by apply/partial_function_zero_extension_on.
      rewrite /A slice_holder_translation_ball /C.
      apply: (@hGrowth (c'+y) (t*r) (mulr_gt0 ht hr)).
      by rewrite /c' addrAC; exact: hWindow y hy.
  - exists 0%E, 0%E; split.
    + by apply/partial_function_zero_extension_off.
    + split; last exact: lexx.
      by apply/partial_function_zero_extension_off.
pose I := (((t ^+ n)^-1)%:E * J)%E.
have hT : 0 < t ^+ n := exprn_gt0 n ht.
have hScale : ((t ^+ n)%:E * I = J)%E.
  by rewrite /I muleA -EFinM mulfV ?gt_eqF // mul1e.
have hAffine := (@slice_holder_affine_ball_integral R n a c r t
  (partial_function_total F) I ht).2.
rewrite hScale in hAffine.
have hI := hAffine hJF.
exists I; split; first exact: hI.
have hVol := @euclidean_closed_ball_normalized_volume R n 0 rho (ltW hRho).
have hInv0 : (0 <= ((t ^+ n)^-1)%:E)%E by rewrite lee_fin invr_ge0; exact: ltW hT.
rewrite /I; apply: le_trans (lee_wpmul2l hInv0 hJbound) _.
rewrite /D hVol -!EFinM lee_fin.
have hProduct :
    (t ^+ n)^-1 * (C * (alpha*rho^+n)) =
    alpha^+2 * gamma * rho^+n *
      ((t ^+ n)^-1 * real_power (t*r) (n%:R-1+delta)).
  rewrite /C expr2.
  ring.
by rewrite hProduct (slice_holder_power_dilation n delta ht hr) mulrA.
Qed.
End SliceHolderAveragedMass.
