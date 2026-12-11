(** Gilbarg and Trudinger (2001), §7.8, p. 159, equation (7.32).
    The integral over the centred ball in the comparison argument
    for the Riesz potential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume ApproximateDifferentialAffine EuclideanLebesgueBoxes
  InnerNormedTopology EuclideanAdditiveGroup EuclideanLebesgueTranslation
  EuclideanAffineSubsetIntegral
  RealPower RealPowerContinuity RealPowerNaturalHausdorff MeasureUP MeasureBasic MeasureIntegralUP MeasureSubsetIntegral
  RealPowerPositiveBaseIterate
  MeasureIntegralComparison MeasurableFunctionUP MeasurableGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph
  EssentialKernelRealCutoffMeasurable EssentialKernelRadialPowerIntegral
  EssentialKernelPowerMeasurability
  TotalScalarCutoff CharacteristicFunctionSealed MeasureFiniteCharacteristicIntegral
  RealTotalCharacteristicBounds VectorDaniellPairingMeasurability
  MeasureFiniteClosure MeasureAlmostBasic MetricClosedBalls TopologicalBorel MeasurePushforward
  PushforwardMeasurabilityTransfer PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialZeroExtension MeasureIntegralGraphEquivalence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gt_7_32_equal_volume_comparison]: the comparison
    with the ball of the same volume in (7.32), p. 159. The two
    indicators have the same integral. Subtract the value of the
    kernel on the boundary of the ball before comparing them. *)
Lemma gt_7_32_equal_volume_comparison (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (A B : set X)
    (k : X -> R) (a c b : R) :
  measure_measurable mu A -> measure_measurable mu B ->
  mu A = a%:E -> mu B = a%:E ->
  0 < c -> is_measure_measurable_function mu (real_total_integrand k) ->
  (forall x, 0 <= k x) -> (forall x, B x -> c <= k x) ->
  (forall x, ~ B x -> k x <= c) ->
  is_measure_subset_integral mu B (real_total_integrand k) b%:E ->
  exists d : R, is_measure_subset_integral mu A (real_total_integrand k) d%:E /\ d <= b.
Proof.
move=> hA hB hVolA hVolB hc hk hNonneg hIn hOut hBI.
pose cut S := total_scalar_cutoff S k.
pose level S := total_scalar_cutoff S (fun _ : X => c).
have hLevel (S : set X) : measure_measurable mu S -> mu S = a%:E ->
    is_measure_integral mu (real_total_integrand (level S)) (c*a)%:E.
  move=> hS eS.
  have h := @measure_positive_characteristic_integral R X mu hm S
    (@CharacteristicFunction.value R X S) c (@CharacteristicFunction.laws R X S) hS hc.
  rewrite eS -EFinM in h.
  have e : (fun x => c * @CharacteristicFunction.value R X S x) = level S.
    by apply: funext => x; rewrite /level /total_scalar_cutoff mulrC.
  by rewrite -e.
have hBcut := (@real_subset_integral_total R X mu B k (cut B) b%:E
  (@total_scalar_cutoff_on R X B k) (@total_scalar_cutoff_off R X B k)).1 hBI.
have hAL := hLevel A hA hVolA.
have hBL := hLevel B hB hVolB.
have hCutMeas : is_measure_measurable_function mu (real_total_integrand (cut A)).
  have h := kernel_real_cutoff_measurable hm hA hk.
  have e : (fun x => if pselect (A x) then k x else 0) = cut A.
    apply: funext=> x; case: pselect=> hx.
    - by rewrite /cut total_scalar_cutoff_on.
    - by rewrite /cut total_scalar_cutoff_off.
  by rewrite -e.
have hDom x : `|cut A x| <= cut B x + level A x.
  case: (pselect (A x))=> hx; case: (pselect (B x))=> hy.
  - rewrite /cut /level !total_scalar_cutoff_on // ger0_norm ?lerDl //.
    exact: ltW hc.
  - rewrite /cut /level total_scalar_cutoff_on // total_scalar_cutoff_off //
      total_scalar_cutoff_on // add0r ger0_norm //.
    exact: hOut x hy.
  - by rewrite /cut /level total_scalar_cutoff_off // total_scalar_cutoff_on //
      total_scalar_cutoff_off // normr0 addr0.
  - by rewrite /cut /level !total_scalar_cutoff_off // normr0 addr0.
have [d [hAI _]] := real_total_dominated_integral hm hCutMeas
  (real_total_integral_add hm hBcut hAL) hDom.
have hOrder x : cut A x - level A x <= cut B x - level B x.
  case: (pselect (A x))=> hx; case: (pselect (B x))=> hy.
  - by rewrite /cut /level !total_scalar_cutoff_on.
  - rewrite /cut /level !(@total_scalar_cutoff_on R X A _ x hx)
      !(@total_scalar_cutoff_off R X B _ x hy) subrr subr_le0.
    exact: hOut x hy.
  - rewrite /cut /level !(@total_scalar_cutoff_off R X A _ x hx)
      !(@total_scalar_cutoff_on R X B _ x hy) subrr subr_ge0.
    exact: hIn x hy.
  - by rewrite /cut /level !total_scalar_cutoff_off.
have hLe := measure_integral_monotone hm (real_total_integral_subtract hm hAI hAL)
  (real_total_integral_subtract hm hBcut hBL) (real_total_pointwise_order_almost hm hOrder).
exists d; split.
- exact: ((@real_subset_integral_total R X mu A k (cut A) d%:E
    (@total_scalar_cutoff_on R X A k) (@total_scalar_cutoff_off R X A k)).2 hAI).
- by move: hLe; rewrite lee_fin lerD2r.
Qed.

Section PotentialKernel.
Variable R : realType.
Variable n : nat.
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation N := (inner_norm hX).
Local Notation omega := (@euclidean_unit_ball_volume R n).

(** Source for [gt_7_32_ball_kernel_integral]: the polar integral
    of |x-y|^(mu-n) appearing in (7.32), with centre zero. The
    use of a punctured ball avoids assigning a value to the singular
    kernel at the centre. *)
Theorem gt_7_32_ball_kernel_integral (mu r : R) :
  (0 < n)%N -> 0 < mu -> 0 < r ->
  is_measure_subset_integral Leb [set x : T | 0 < N x <= r]
    (real_total_integrand (fun x => real_power (N x) (mu-n%:R)))
    (((n%:R * omega) * (mu^-1 * real_power r mu))%R)%:E.
Proof.
move=> hn hmu hr.
have e : (n%:R + (mu-n%:R) : R) = mu by ring.
have hExp : (0 < n%:R + (mu-n%:R)) by rewrite e.
have hI := @essential_kernel_ball_power_integral R n (mu-n%:R) r hn hExp hr.
rewrite e in hI.
apply: (@real_subset_integral_total R T Leb [set x : T | 0 < N x <= r]
  _ _ _ _ _).2 hI.
- by move=> x hx; rewrite /essential_kernel_ball_power_integrand hx.
- move=> x hx; rewrite /essential_kernel_ball_power_integrand.
  by case: ifP=> //; move=> h; exact: (hx h).
Qed.

(** Source for [gt_7_32_radial_order]: (7.32) compares the Riesz
    kernel on the two sides of the sphere. Its radial power has
    nonpositive exponent. *)
Local Lemma gt_7_32_radial_order (q s t : R) :
  q <= 0 -> 0 < s -> s <= t -> real_power t q <= real_power s q.
Proof.
move=> hq hs hst.
have ht := lt_le_trans hs hst.
case: (eqVneq q 0)=> [->|hnz]; first by rewrite !real_power_zero_exponent.
have hq' : 0 < -q by rewrite oppr_gt0 lt_neqAle hnz hq.
rewrite -[q]opprK (@real_power_negative_exponent R t (-q) ht)
  (@real_power_negative_exponent R s (-q) hs).
have hP := @real_power_strictly_positive R s (-q) hs.
have hQ := @real_power_strictly_positive R t (-q) ht.
by rewrite (lef_pV2 hQ hP) (@real_power_order_embedding R s t (-q) (ltW hs) (ltW ht) hq').
Qed.

(** Source for [gt_7_32_centered_kernel_bound]: the comparison in
    (7.32) for the kernel centred at zero. The radius r is the
    radius of a ball of the same volume as the integration set. *)
Theorem gt_7_32_centered_kernel_bound (mu r : R) (A : set T) :
  (0 < n)%N -> 0 < mu <= n%:R -> 0 < r ->
  measure_measurable Leb A -> Leb A = (omega * r^+n)%:E ->
  exists d : R,
    is_measure_subset_integral Leb A
      (real_total_integrand (fun x => real_power (N x) (mu-n%:R))) d%:E /\
    d <= (n%:R * omega) * (mu^-1 * real_power r mu).
Proof.
move=> hn /andP [hMu hMn] hr hA hMA.
pose B : set T := [set x : T | 0 < N x <= r].
have hBall : B = metric_closed_ball (0 : T) r `\` [set (0 : T)].
  apply/seteqP; split=> x.
  - move=> /andP [hPos hRadius]; split.
    + by rewrite /metric_closed_ball /= inner_metric_normE subr0.
    + by move=> hx; rewrite hx inner_norm0 ltxx in hPos.
  - move=> [hRadius hx]; apply/andP; split.
    + by rewrite inner_norm_gt0; apply/eqP.
    + by move: hRadius; rewrite /metric_closed_ball /= inner_metric_normE subr0.
have hm := euclidean_lebesgue_is_measure R n.
have hZero : Leb [set (0 : T)] = 0%E.
  have h := @positive_euclidean_singleton_null R n.-1 0.
  by rewrite (prednK hn) in h.
have hZM := measure_null_measurable hm hZero.
have hBM : measure_measurable Leb B.
  have hClosed := @metric_closed_ball_closed R T 0 r.
  have hBallM := @euclidean_borel_measurable R n _ (closed_borel_set hClosed).
  by rewrite hBall; exact: (measure_measurable_difference hm hBallM hZM).
have hMB : Leb B = (omega * r^+n)%:E.
  have hSplit := hZM (metric_closed_ball (0 : T) r).
  have hSub : (metric_closed_ball (0 : T) r `&` [set (0 : T)]) `<=` [set (0 : T)] by move=> x [_ hx].
  symmetry; move: hSplit.
  by rewrite (measure_null_subset hm hSub hZero) -hBall add0e
    euclidean_closed_ball_normalized_volume ?ltW.
pose q := mu-n%:R.
have hq : q <= 0 by rewrite /q subr_le0.
have hInt := @gt_7_32_ball_kernel_integral mu r hn hMu hr.
apply: (@gt_7_32_equal_volume_comparison R T Leb hm A B
  (fun x => real_power (N x) q) (omega*r^+n) (real_power r q) _ hA hBM hMA hMB _ _ _ _ _ hInt).
- exact: real_power_strictly_positive.
- exact: essential_kernel_radial_power_measurable.
- move=> x; exact: real_power_nonnegative.
- move=> x /andP [hPos hRadius]; exact: gt_7_32_radial_order hq hPos hRadius.
- move=> x hx; have hN0 := inner_norm_nonnegative hX x.
  case: (ltP 0 (N x))=> hPos.
  - have hRadius : r <= N x.
      case: (leP r (N x))=> // h; exfalso; apply: hx.
      by apply/andP; split; [exact: hPos | exact: ltW h].
    exact: gt_7_32_radial_order hq hr hRadius.
  - have e : N x = 0 by apply/eqP; rewrite eq_le hPos hN0.
    rewrite e; case: (eqVneq q 0)=> [->|h]; first by rewrite !real_power_zero_exponent.
    by rewrite real_power_zero_base // real_power_nonnegative.
Qed.

(** Source for [gt_7_32_kernel_bound]: inequality (7.32), p. 159.
    Translate the kernel centre to zero and choose the ball of the
    same volume. The bound is expressed using the volume of the
    unit ball and the radius determined by the volume of A. *)
Theorem gt_7_32_kernel_bound (mu v : R) (A : set T) (x : T) :
  (0 < n)%N -> 0 < mu <= n%:R -> 0 < v ->
  measure_measurable Leb A -> Leb A = v%:E ->
  exists d : R,
    is_measure_subset_integral Leb A
      (real_total_integrand (fun y => real_power (N (y-x)) (mu-n%:R))) d%:E /\
    d <= (n%:R * omega) * (mu^-1 * real_power (v/omega) (mu/n%:R)).
Proof.
move=> hn hmu hv hA hVol.
have hOmega := (euclidean_unit_ball_volumeE R n).2.
have hnR : (0 < n%:R :> R) by rewrite ltr0n.
have hvO : 0 < v/omega by rewrite divr_gt0.
pose r := real_power (v/omega) (n%:R)^-1.
have hr : 0 < r := real_power_strictly_positive _ hvO.
have eRadius : r^+n = v/omega.
  by rewrite /r -real_power_natural_exponent ?real_power_nonnegative //
    real_power_inverse_power ?ltW.
have eVolume : omega * r^+n = v.
  by rewrite eRadius mulrC divfK ?gt_eqF.
pose tau := @euclidean_translation R n x.
pose A' := tau @^-1` A.
have hTau : injective tau := can_inj (@euclidean_translationK R n x).
have hPush := @euclidean_lebesgue_translation_pushforward R n x.
have hA' : measure_measurable Leb A'.
  apply: (@measure_pushforward_preimage_measurable R T T tau Leb A hTau).
  by rewrite /tau hPush.
have hVol' : Leb A' = (omega*r^+n)%:E.
  change (measure_pushforward tau Leb A = (omega*r^+n)%:E).
  by rewrite /tau hPush hVol eVolume.
have [d [hInt hLe]] := gt_7_32_centered_kernel_bound hn hmu hr hA' hVol'.
exists d; split.
- pose w := real_total_integrand (fun y : T => real_power (N (y-x)) (mu-n%:R)).
  have eA : tau @` A' = A.
    apply/seteqP; split=> [y [z hz <-]|y hy]; first exact: hz.
    exists (y-x).
    - change (A (x+(y-x))); by rewrite addrC subrK.
    - change (x+(y-x)=y); by rewrite addrC subrK.
  rewrite -eA; apply: (@euclidean_translation_subset_integral_iff R n x A' w d%:E).2.
  apply: (measure_integral_graph_equivalent _ hInt)=> y z.
  rewrite !partial_function_zero_extension_graph.
  have e : x + y - x = y by rewrite (addrC x y) addrK.
  change ((A' y /\ partial_function_graph
      (real_total_integrand (fun t => real_power (N t) (mu-n%:R))) y z) \/
      (~ A' y /\ z = 0%E) <->
    (A' y /\ partial_function_graph w (x+y) z) \/ (~ A' y /\ z = 0%E)).
  by rewrite /w !real_total_integrand_graph e.
- have /andP [hMu _] := hmu.
  have hInv : 0 < (n%:R : R)^-1 by rewrite invr_gt0.
  by move: hLe; rewrite /r (real_power_positive_iterate (ltW hvO) hInv hMu)
      (mulrC (n%:R)^-1 mu).
Qed.

(** Source for [gt_7_12_kernel_power_integral]: the kernel norm
    computed in Lemma 7.12, pp. 159–160, in the case mu=1. The
    positive exponent eta is the one used in (7.32) for the qth
    power of the Riesz kernel. *)
Theorem gt_7_12_kernel_power_integral (q v : R) (A : set T) (x : T) :
  (0 < n)%N -> 1 <= q -> (n%:R-1)*q < n%:R -> 0 < v ->
  measure_measurable Leb A -> Leb A = v%:E ->
  let eta := n%:R + (1-n%:R)*q in
  exists d : R,
    is_measure_subset_integral Leb A
      (real_total_integrand (fun y => real_power (real_power (N (y-x)) (1-n%:R)) q)) d%:E /\
    d <= (n%:R * omega) * (eta^-1 * real_power (v/omega) (eta/n%:R)).
Proof.
move=> hn hq hExp hv hA hV eta.
have hn1 : (1 <= n%:R :> R) by rewrite ler1n.
have hq0 : 0 < q := lt_le_trans ltr01 hq.
have eNeg : (1-n%:R : R) = -(n%:R-1) by ring.
have etaPos : 0 < eta by rewrite /eta eNeg mulNr subr_gt0.
have etaLe : eta <= n%:R.
  have hNeg : (1-n%:R)*q <= 0.
    apply: mulr_le0_ge0 (ltW hq0).
    by rewrite subr_le0.
  by have h := lerD (lexx (n%:R : R)) hNeg; rewrite addr0 in h.
have hEta : 0 < eta <= n%:R by apply/andP; split.
have [d [hInt hBound]] := gt_7_32_kernel_bound x hn hEta hv hA hV.
exists d; split; last exact: hBound.
have e : eta - n%:R = (1-n%:R)*q by rewrite /eta; ring.
have hPower y : real_power (real_power (N (y-x)) (1-n%:R)) q =
                 real_power (N (y-x)) (eta-n%:R).
  rewrite e; case: (eqVneq (N (y-x)) 0)=> [->|hnz].
  - case: (eqVneq (1-n%:R : R) 0)=> [->|ha].
    + by rewrite mul0r !real_power_zero_exponent real_power_one_base.
    + have hqN := lt0r_neq0 hq0.
      by rewrite (real_power_zero_base ha) (real_power_zero_base hqN)
        (real_power_zero_base (mulf_neq0 ha hqN)).
  - have hPos : 0 < N (y-x) by rewrite lt_neqAle eq_sym hnz inner_norm_nonnegative.
    exact: real_power_positive_base_iterate hPos.
have eFun : (fun y => real_power (real_power (N (y-x)) (1-n%:R)) q) =
    (fun y => real_power (N (y-x)) (eta-n%:R)) := funext hPower.
by rewrite eFun.
Qed.

End PotentialKernel.
