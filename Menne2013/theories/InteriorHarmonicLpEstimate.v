(** Menne (2013), proof of Theorem 3.4, p. 724. The
    half-ball gradient bound yields the homogeneous Lp estimate
    with the printed radius exponent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric Hom CoveringFamilyUP MetricClosedBalls CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic ClassOneWeakHarmonic
  EllipticTestGradient EllipticLocalMeasurability EllipticL2
  EuclideanBallVolume RealPower RealPowerContinuity RealPowerNaturalHausdorff RealPowerSuccessor
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  FiniteMeasureBoundedNorm MeasurableNormedFunctionUP MeasurableNormSuperlevels
  MeasurableGraphEquivalence MeasurableFunctionUP MeasurableTotalBasic
  TotalScalarMeasurability TotalScalarLpUP TotalScalarLpFiniteSeminorm PartialFunctionBasic
  SummableRealFunctionUP RadialHolderExtensionPolar.
From GT2001 Require Import PotentialLpHolder.
From Menne2013 Require Import NearIdentityLoadNorm.
From Menne2013 Require Import InteriorHarmonicHalfBall.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHarmonicLpEstimate.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := (@metric_open_ball R T).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W h b := (is_measure_integral (mu W) (real_total_integrand h) b%:E).
Variables (A : S_m H R^o 2) (c M : R).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L W := (total_scalar_lp (mu W) p%:E).
Local Notation N W := (finite_total_scalar_lp_norm (mu W) p%:E).

Theorem menne_3_4_harmonic_half_ball_gradient_lp :
  exists C : R, 0 <= C /\
  forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (a : T) r j, 0 < r -> B a r `<=` U ->
    I (B a r) (fun x => NY (f x)) j ->
    let F x := NH (@current_map_differential R m k U f x) in
    L (B a (r/2)) F /\ N (B a (r/2)) F <= C*real_power r (-m%:R-1+m%:R/p)*j.
Proof.
have [C0 [hC0 hEstimate]] := @menne_3_4_harmonic_half_ball_gradient_pointwise R n k A c M hcM hM hStrong.
pose v0 := @euclidean_unit_ball_volume R m * ((2:R)^+m)^-1.
pose C := C0*real_power v0 p^-1.
have hV0 : 0 <= v0.
  have hi : 0 <= ((2:R)^+m)^-1 by rewrite invr_ge0 exprn_ge0 ?ler0n.
  exact: mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) hi.
have hC : 0 <= C := mulr_ge0 hC0 (real_power_nonnegative _ _).
exists C; split; first exact hC.
move=> U f hHarm a r j hr hBU hI F.
pose s := r/2.
pose W := B a s.
pose dF := @current_map_differential R m k U f.
have hs : 0 < s := divr_gt0 hr (ltr0n R 2).
have hsr : s < r by rewrite /s ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have hW : W `<=` U by move=> x hx; exact: hBU x (lt_trans hx hsr).
have hNonneg x : 0 <= F x := inner_norm_nonnegative hH (dF x).
have hJ : 0 <= j.
  have h := @total_integral_nonnegative R T (mu (B a r)) _ _ (hm (B a r))
    (fun x => inner_norm_nonnegative hY (f x)) hI.
  by move: h; rewrite lee_fin.
pose Q := C0*(r^+m.+1)^-1*j.
have hQ : 0 <= Q by rewrite /Q !mulr_ge0 // invr_ge0 exprn_ge0 ?ltW.
have hBound x : W x -> F x <= Q by move=> hx; exact: (@hEstimate U f hHarm a r j hr hBU hI x (ltW hx)).
have hdF := @elliptic_restricted_continuous_field_measurable R m H _ hH U W dF hW
  (@elliptic_gradient_hilbert_continuous R m k U f (hHarm.1 1%N)).
have hDM := @elliptic_inner_norm_measurable R T (mu W) H (@euclidean_hom_inner_product R m k) hH _ (hm W) hdF.
have hNorm := @measurable_norm_function R T H NH GH (mu W) (hm W) (partial_function_total (dF : T -> HN)) hDM.
have hFM : is_measure_measurable_function (mu W) (total_scalar_function F).
  apply: (@real_total_scalar_measurable R T (mu W) (hm W)).
  apply: (measurable_function_graph_equivalent _ hNorm)=> x z.
  change ((exists v : HN, dF x=v /\ NH v=z) <-> F x=z).
  by split; [move=> [v [<- hv]]|move=> hz; exists (dF x : HN)].
pose mass := v0*r^+m.
have hMass0 : 0 <= mass := mulr_ge0 hV0 (exprn_ge0 _ (ltW hr)).
have hMass : mu W setT=mass%:E.
  rewrite /W /measure_restrict setIT.
  have e : B a s=[set x : T | `|x-a| < s] by
    apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite e euclidean_ball_measure // /s /mass /v0 exprMn exprVn [r^+m*_]mulrC mulrA.
have hIntegral := @finite_measure_constant_integral R T (mu W) (hm W) mass (real_power Q p) hMass.
have hIp : I W (fun _ : T => real_power `|Q| p) (real_power Q p*mass).
  apply: (measure_integral_graph_equivalent _ hIntegral)=> x z.
  by rewrite real_total_integrand_graph (ger0_norm hQ).
have hConst : is_measure_measurable_function (mu W) (total_scalar_function (fun _ : T => Q)).
  exact: (@measurable_total_constant R T ST (mu W) (hm W) Q).
have [hQL hQN] := @gt_scalar_lp_of_power R T (mu W) (hm W) p
  (fun _ : T => Q) _ hp (mulr_ge0 (real_power_nonnegative _ _) hMass0) hConst hIp.
have hAE : measure_almost_everywhere (mu W) [set x : T | F x <= Q].
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb W))=> x hx.
  exact: hBound x hx.
have [hF hFQ] := @menne_3_2_positive_lp_almost_domination R T (mu W) (hm W) p F
  (fun _ : T => Q) hQL hFM hNonneg (fun _ => hQ) hAE.
split; first exact hF.
rewrite hQN real_power_product ?real_power_nonnegative // real_power_root_cancel ?(lt_le_trans ltr01 hp) // in hFQ.
apply: le_trans hFQ _.
have ePow : real_power mass p^-1 = real_power v0 p^-1 * real_power r (m%:R/p).
  rewrite /mass (@real_power_product R v0 (r^+m) p^-1 hV0 (exprn_ge0 _ (ltW hr))).
  congr (real_power v0 p^-1 * _).
  rewrite -(@real_power_natural_exponent R r m (ltW hr)).
  by rewrite real_power_positive_iterate ?ltW // invr_gt0 (lt_le_trans ltr01 hp).
have eRadius : (r^+m.+1)^-1 = real_power r (-m.+1%:R).
  by rewrite (@real_power_negative_exponent R r _ hr)
    (@real_power_natural_exponent R r m.+1 (ltW hr)).
rewrite ePow /Q /C eRadius.
have e : C0*real_power r (-m.+1%:R)*j*(real_power v0 p^-1*real_power r (m%:R/p)) =
  C0*real_power v0 p^-1*(real_power r (-m.+1%:R)*real_power r (m%:R/p))*j by ring.
have eExponent : (-m.+1%:R+m%:R/p : R)=(-m%:R-1+m%:R/p).
  by rewrite -(natr1 m) opprD.
by rewrite e -(@real_power_add_exponents_positive R r _ _ hr) eExponent.
Qed.
End InteriorHarmonicLpEstimate.
