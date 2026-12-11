(** Federer (1969), 5.2.8, p. 544, first line, using the
    regularisation of 4.1.2, pp. 346-347: a bounded Hölder
    continuous map with values in a Banach space is the uniform limit
    of maps of class infinity which satisfy the same bound and the
    same Hölder condition. The maps are the convolutions with the
    dilated smooth kernels of 4.1.2 at the radii 1/(k+1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric CompleteMetricUP NormDifferentialUP
  NormClassOneUP NormRegularity RealPower HolderPowerCutoff PartialFunctionBasic
  MeasureVectorIntegralUP EuclideanLebesgueDimensions
  SmoothingKernelUP SmoothingKernelExistence SmoothingDilationUP SmoothingDilationExistence
  SmoothingDilationSmooth SmoothingDilationIntegral SmoothingDilationNonzeroRadius
  SmoothingConvolutionUP NormedSmoothingSubstitution ContinuousKernelConstantIntegral
  UnitKernelVectorDifference ContinuousCompactConvolution ContinuousSmoothingSmoothness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HolderRegularization.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Variable U : lmodType R.
Variable NU : U -> R.
Hypothesis hNU : is_real_norm NU.
Hypothesis hU : is_complete_metric_space (real_norm_metric_space hNU).
Variable f : X -> U.

(** Source for [holder_regularization_continuous]: Federer 5.2.8,
    p. 542. A Hölder condition with positive exponent makes the
    input continuous on the whole space, the hypothesis of the
    regularisation in 4.1.2, p. 347. *)
Lemma holder_regularization_continuous delta beta :
  0 < delta -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  norm_class_zero N NU (fun _ => True) f.
Proof.
move=> hDelta hBeta hHolder a _; split.
  by exists 1; split=> // h _.
move=> eta hEta.
have hBudget : 0 < eta/2 by rewrite divr_gt0 // ltr0n.
have hC : 0 < beta+1 by lra.
have [d [hd hRadius]] :=
  @holder_positive_power_cutoff R (beta+1) delta (eta/2) hC hDelta hBudget.
exists d; split=> // h _ hh.
have hDiff : (a+h) - a = h by rewrite addrAC subrr add0r.
have hPow := hRadius (N h) (real_seminorm_nonnegative hN.1 _) (ltW hh).
have hBeta1 : beta <= beta+1 by lra.
have hScale := ler_wpM2r (real_power_nonnegative (N h) delta) hBeta1.
have hH := hHolder (a+h) a; rewrite hDiff in hH.
apply: le_lt_trans (le_trans hH (le_trans hScale hPow)) _.
lra.
Qed.

Variable phi : X -> R.
Hypothesis hPhi : is_smoothing_kernel phi.
Variable family : R -> X -> R.
Hypothesis hFamily : is_smoothing_dilation phi family.

(** Source for [smoothing_convolution_vector_bound]: Federer 4.1.2,
    p. 347, used in 5.2.8, p. 544. The convolution with the
    nonnegative kernel of integral one preserves a bound of the norm. *)
Lemma smoothing_convolution_vector_bound e M (g : X -> U) :
  0 < e -> is_smoothing_convolution hNU (family e) f g ->
  (forall x, NU (f x) <= M) -> forall x, NU (g x) <= M.
Proof.
move=> he hConv hM x.
have hSmooth := @smoothing_dilation_smooth R m phi hPhi family hFamily e he.
have hNonneg := @smoothing_dilation_nonnegative R m phi hPhi family hFamily e he.
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily e he.
have hIntegral := @normed_smoothing_convolution_alternate_integral R m U NU hNU
  (family e) f g hConv x.
have hConst := @continuous_kernel_constant_integral R m U NU hNU hU (family e) e 1 0
  hSmooth (@smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily e he) hMass.
rewrite scale1r in hConst.
have hOscillation z : family e z != 0 -> NU (f (x-z) - 0) <= M.
  by move=> _; rewrite subr0; exact: hM.
have hBound := @unit_weight_vector_difference_bound R X U NU hNU
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m)
  (family e) (fun z => f (x-z)) (fun _ => 0) (g x) 0 M
  hNonneg hMass hIntegral hConst hOscillation.
by rewrite subr0 in hBound.
Qed.

(** Source for [smoothing_convolution_holder]: Federer 4.1.2,
    p. 347, used in 5.2.8, p. 544. The convolution with the
    nonnegative kernel of integral one preserves a Hölder condition,
    since (Phi*f)(x) is the integral of Phi(z) f(x-z) dz. *)
Lemma smoothing_convolution_holder e delta beta (g : X -> U) :
  0 < e -> is_smoothing_convolution hNU (family e) f g ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  forall x y, NU (g x - g y) <= beta * real_power (N (x-y)) delta.
Proof.
move=> he hConv hHolder x y.
have hNonneg := @smoothing_dilation_nonnegative R m phi hPhi family hFamily e he.
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily e he.
have hIx := @normed_smoothing_convolution_alternate_integral R m U NU hNU
  (family e) f g hConv x.
have hIy := @normed_smoothing_convolution_alternate_integral R m U NU hNU
  (family e) f g hConv y.
apply: (@unit_weight_vector_difference_bound R X U NU hNU
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m)
  (family e) (fun z => f (x-z)) (fun z => f (y-z)) (g x) (g y) _
  hNonneg hMass hIx hIy)=> z _.
have hDiff : (x-z) - (y-z) = x - y by rewrite opprB addrA subrK.
have hH := hHolder (x-z) (y-z); rewrite hDiff in hH; exact: hH.
Qed.

(** Source for [smoothing_convolution_holder_error]: Federer 4.1.2,
    p. 347, used in 5.2.8, p. 544. The kernel at radius e vanishes
    outside the ball of radius e, hence the convolution differs from
    the Hölder input by at most beta e^delta. *)
Lemma smoothing_convolution_holder_error e delta beta (g : X -> U) :
  0 < e -> 0 < delta -> 0 <= beta ->
  is_smoothing_convolution hNU (family e) f g ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  forall x, NU (g x - f x) <= beta * real_power e delta.
Proof.
move=> he hDelta hBeta hConv hHolder x.
have hSmooth := @smoothing_dilation_smooth R m phi hPhi family hFamily e he.
have hNonneg := @smoothing_dilation_nonnegative R m phi hPhi family hFamily e he.
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily e he.
have hIntegral := @normed_smoothing_convolution_alternate_integral R m U NU hNU
  (family e) f g hConv x.
have hConst := @continuous_kernel_constant_integral R m U NU hNU hU (family e) e 1 (f x)
  hSmooth (@smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily e he) hMass.
rewrite scale1r in hConst.
apply: (@unit_weight_vector_difference_bound R X U NU hNU
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m)
  (family e) (fun z => f (x-z)) (fun _ => f x) (g x) (f x) _
  hNonneg hMass hIntegral hConst)=> z hz.
have hRadius := @smoothing_dilation_nonzero_radius R m phi family hPhi hFamily e he z hz.
have hDiff : (x-z) - x = - z by rewrite addrAC subrr add0r.
have hH := hHolder (x-z) x; rewrite hDiff (real_seminorm_negate hN.1) in hH.
apply: (le_trans hH); apply: ler_wpM2l=> //.
exact: (real_power_monotone (real_seminorm_nonnegative hN.1 _) (ltW hRadius) hDelta).
Qed.

End HolderRegularization.

Section HolderRegularizationSequence.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Variable U : lmodType R.
Variable NU : U -> R.
Hypothesis hNU : is_real_norm NU.
Hypothesis hU : is_complete_metric_space (real_norm_metric_space hNU).

(** Source for [holder_regularization_convolution]: Federer 5.2.8,
    p. 544, first line, by the regularisation of 4.1.2,
    pp. 346-347. With a smoothing kernel Phi and its dilations,
    the maps Phi_(1/(k+1))*f are of class infinity, keep the bound
    and the Hölder condition of f, and differ from f by at most
    beta (1/(k+1))^delta. *)
Theorem holder_regularization_convolution (f : X -> U) M beta delta :
  0 < delta -> 0 <= beta ->
  (forall x, NU (f x) <= M) ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  exists phi : X -> R, exists family : R -> X -> R, exists fk : nat -> X -> U,
    [/\ is_smoothing_kernel phi, is_smoothing_dilation phi family,
      forall k, is_smoothing_convolution hNU (family (k.+1%:R)^-1) f (fk k),
      forall k, norm_class_all_orders hN hNU setT (fk k) &
      [/\ forall k x, NU (fk k x) <= M,
        forall k x y, NU (fk k x - fk k y) <= beta * real_power (N (x-y)) delta &
        forall k x, NU (fk k x - f x) <= beta * real_power (k.+1%:R)^-1 delta]].
Proof.
move=> hDelta hBeta hM hHolder.
have hCont := holder_regularization_continuous hDelta hBeta hHolder.
have [phi hPhi] := @smoothing_kernel_exists R m.
have [family hFamily] := @smoothing_dilation_exists R m phi.
have hPos k : 0 < (k.+1%:R : R)^-1 by rewrite invr_gt0 ltr0Sn.
have hExist k : exists g : X -> U,
    is_smoothing_convolution hNU (family (k.+1%:R)^-1) f g.
  exact: (@continuous_compact_convolution_exists R m U NU hNU hU f hCont
    (family (k.+1%:R)^-1)
    (@smoothing_dilation_smooth R m phi hPhi family hFamily _ (hPos k))
    (k.+1%:R)^-1
    (@smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily _ (hPos k))).
have [fk hfk] := choice hExist.
exists phi, family, fk; split=> //.
- move=> k.
  exact: (@continuous_smooth_convolution_smooth R m U NU hNU hU f hCont
    (family (k.+1%:R)^-1) (k.+1%:R)^-1 (fk k)
    (@smoothing_dilation_smooth R m phi hPhi family hFamily _ (hPos k))
    (@smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily _ (hPos k))
    (hfk k)).
split.
- move=> k; exact: (smoothing_convolution_vector_bound hU hPhi hFamily (hPos k) (hfk k) hM).
- move=> k; exact: (smoothing_convolution_holder hPhi hFamily (hPos k) (hfk k) hHolder).
- move=> k; exact: (smoothing_convolution_holder_error hU hPhi hFamily (hPos k) hDelta hBeta
    (hfk k) hHolder).
Qed.

(** Source for [holder_regularization]: Federer 5.2.8, p. 544,
    first line, by the regularisation of 4.1.2, pp. 346-347.
    A bounded Hölder continuous map is the uniform limit of maps of
    class infinity with the same bound and the same Hölder
    condition. *)
Theorem holder_regularization (f : X -> U) M beta delta :
  0 < delta -> 0 <= beta ->
  (forall x, NU (f x) <= M) ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  exists fk : nat -> X -> U,
    [/\ forall k, norm_class_all_orders hN hNU setT (fk k),
      forall k x, NU (fk k x) <= M,
      forall k x y, NU (fk k x - fk k y) <= beta * real_power (N (x-y)) delta,
      forall k x, NU (fk k x - f x) <= beta * real_power (k.+1%:R)^-1 delta &
      forall tolerance : R, 0 < tolerance -> exists k0 : nat, forall k : nat,
        (k0 <= k)%N -> forall x, NU (fk k x - f x) < tolerance].
Proof.
move=> hDelta hBeta hM hHolder.
have [phi [family [fk [_ _ _ hSmooth [hBound hHold hErr]]]]] :=
  holder_regularization_convolution hDelta hBeta hM hHolder.
exists fk; split=> // tolerance hTol.
have hBudget : 0 < tolerance/2 by rewrite divr_gt0 // ltr0n.
have hC : 0 < beta+1 by lra.
have [d [hd hRadius]] :=
  @holder_positive_power_cutoff R (beta+1) delta (tolerance/2) hC hDelta hBudget.
have hdi : 0 <= d^-1 by rewrite invr_ge0 ltW.
have /andP [_ hTrunc] := truncn_itv hdi.
exists (Num.truncn d^-1)=> k hk x.
have hPos : 0 < (k.+1%:R : R)^-1 by rewrite invr_gt0 ltr0Sn.
have hk1 : ((Num.truncn d^-1).+1%:R : R) <= k.+1%:R by rewrite ler_nat ltnS.
have hSmall : (k.+1%:R : R)^-1 <= d.
  have hlt : d^-1 < k.+1%:R := lt_le_trans hTrunc hk1.
  rewrite -[d]invrK ltW // ltf_pV2 ?posrE ?invr_gt0 ?ltr0Sn //.
have hPow := hRadius _ (ltW hPos) hSmall.
have hBeta1 : beta <= beta+1 by lra.
have hScale := ler_wpM2r (real_power_nonnegative (k.+1%:R : R)^-1 delta) hBeta1.
apply: le_lt_trans (le_trans (hErr k x) (le_trans hScale hPow)) _.
lra.
Qed.

End HolderRegularizationSequence.
