(** Federer (1969), 4.2.26, p. 431. Approximate a translated
    cubical weight by continuous nonnegative functions, each
    vanishing on a neighborhood of the singular weight set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground NormMetricScaleContinuity
  ExtendedRealReciprocalBounds EuclideanAdditiveGroup
  CubicalRetraction CubicalRetractionIntegralWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.

Section NuDeformationWeightedConvergenceCutoff.
Variable R : realType.
Variable n d : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation u := (@cubical_retraction_weight R n d).
Local Notation w := (@cubical_weight_power R n d).
Local Notation r k := (k.+1%:R : R).
Local Notation delta k := ((r k)^-1).

(** Source for [nu_deformation_weight_profile]: continuous cutoffs
    of the weight of 4.2.7(1), p. 404, to combine the weak
    variation limits of p. 427 with the deformation of p. 431.
    The profile vanishes up to (k+1)^-1 and agrees with the
    weight power from 2(k+1)^-1 upward, in every degree. *)
Definition nu_deformation_weight_profile k (a x : E) : R :=
  ((Order.max (delta k) (u (a + x)))^-1)^+d *
  Order.min 1 (Order.max 0 (r k * u (a + x) - 1)).
Local Notation g := nu_deformation_weight_profile.

(** Source for [rpos]: Federer 4.2.26, p. 431,
    the cutoff scale is positive. *)
Let rpos k : 0 < r k.
Proof. by rewrite ltr0n. Qed.

(** Source for [dpos]: Federer 4.2.26, p. 431,
    the weight truncation level is positive. *)
Let dpos k : 0 < delta k.
Proof. by rewrite invr_gt0 rpos. Qed.

(** Source for [mxpos]: Federer 4.2.26, p. 431,
    the truncated denominator is positive. *)
Let mxpos k x : 0 < Order.max (delta k) (u x).
Proof. by rewrite lt_max dpos. Qed.

(** Source for [ramp_range]: Federer 4.2.26, p. 431,
    the cutoff profile takes values between zero and one. *)
Let ramp_range k x : 0 <= Order.min 1 (Order.max 0 (r k * u x - 1)) <= 1.
Proof.
apply/andP; split.
  by rewrite le_min ler01 le_max lexx.
by rewrite ge_min lexx.
Qed.

(** Source for [power_mono]: Federer 4.2.26, p. 431,
    nonnegative powers preserve the order of the cutoffs. *)
Let power_mono (x y : R) p : 0 <= x -> x <= y -> x ^+ p <= y ^+ p.
Proof.
move=> hx hxy; have hy := le_trans hx hxy.
elim: p => [|p ih]; first by rewrite !expr0.
rewrite !exprS.
exact: (le_trans (ler_wpM2r (exprn_ge0 p hx) hxy) (ler_wpM2l hy ih)).
Qed.

(** Source for [nu_deformation_weight_profile_continuous]: continuity
    of the cutoffs by the Lipschitz bound in Federer 4.2.6,
    p. 403, supplying compact tests for 4.2.26, pp. 427, 431. *)
Lemma nu_deformation_weight_profile_continuous k a :
  continuous (g k a : E -> real_line_metric R).
Proof.
have hU : continuous (u : E -> real_line_metric R).
  apply: (@metric_fixed_lipschitz_continuous R E (real_line_metric R) u 1).
    exact: ler01.
  move=> x y; rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
  exact: federer_4_2_6_weight_lipschitz.
pose U x : R := u (a + x).
have hUA : continuous (U : E -> real_line_metric R).
  move=> x.
  exact: (@continuous_comp E E (real_line_metric R) (euclidean_translation a)
    u x (@euclidean_translation_continuous R n a x) (hU (a + x))).
pose inv x := (Order.max (delta k) (U x))^-1.
have hConst c : continuous (fun _ : E => (c : real_line_metric R)).
  exact: cst_continuous.
have hInv : continuous (inv : E -> real_line_metric R).
  move=> x; apply: (@continuousV R E (fun y => Order.max (delta k) (U y)) x).
    by rewrite (gt_eqF (mxpos k (a + x))).
  exact: (@continuous_max R E (fun _ => delta k) U x
    (hConst (delta k) x) (hUA x)).
have hPower p : continuous (fun x : E => (inv x)^+p : real_line_metric R).
  elim: p => [|p ih].
    have -> : (fun x : E => (inv x)^+0 : real_line_metric R) = fun _ => 1.
      by apply: funext=> x; rewrite expr0.
    exact: cst_continuous.
  have -> : (fun x : E => (inv x)^+p.+1 : real_line_metric R) =
      fun x => inv x * (inv x)^+p.
    by apply: funext=> x; rewrite exprS.
  move=> x; exact: (@continuousM R E inv (fun y => (inv y)^+p) x
    (hInv x) (ih x)).
move=> x; rewrite /g.
apply: (@continuousM R E (fun y => (inv y)^+d)
  (fun y => Order.min 1 (Order.max 0 (r k * U y - 1))) x).
  exact: hPower d x.
apply: (@continuous_min R E (fun _ => 1)
  (fun y => Order.max 0 (r k * U y - 1)) x); first exact: hConst 1 x.
apply: (@continuous_max R E (fun _ => 0) (fun y => r k * U y - 1) x).
  exact: hConst 0 x.
apply: (@continuousB R R^o E (fun y => r k * U y) (fun _ => 1) x).
  exact: (@continuousM R E (fun _ => r k) U x (hConst (r k) x) (hUA x)).
exact: hConst 1 x.
Qed.

(** Source for [nu_deformation_weight_profile_bounds]: the
    continuous cutoffs are nonnegative and bounded by the
    original weight of 4.2.7, p. 404, including the value at zero. *)
Lemma nu_deformation_weight_profile_bounds k a x :
  0 <= g k a x /\ ((g k a x)%:E <= w (a + x))%E.
Proof.
have hRec0 : 0 <= (Order.max (delta k) (u (a + x)))^-1.
  by rewrite invr_ge0; exact: ltW (mxpos k (a + x)).
have hPow0 := exprn_ge0 d hRec0.
have /andP [hR0 hR1] := ramp_range k (a + x).
split; first exact: mulr_ge0 hPow0 hR0.
rewrite /w /cubical_weight_power; case: eqP=> [_|hNZ]; first exact: leey.
have /andP [hU0 _] := federer_4_2_6_weight_bounds d (a + x).
have hU : 0 < u (a + x) by rewrite lt_def hU0 andbT; apply/eqP.
have hRec : (Order.max (delta k) (u (a + x)))^-1 <= (u (a + x))^-1.
  by rewrite (@lef_pV2 R _ _ (mxpos k (a + x)) hU) le_max lexx orbT.
rewrite lee_fin -exprVn /g.
apply: le_trans _ (power_mono d hRec0 hRec).
apply: (le_trans (ler_wpM2l hPow0 hR1)).
by rewrite mulr1.
Qed.

(** Source for [nu_deformation_weight_profile_monotone]: later
    cutoffs increase to the weighted variation integrand in
    Federer 4.2.26, p. 431, away from its null singular set. *)
Lemma nu_deformation_weight_profile_monotone k l a x :
  (k <= l)%N -> g k a x <= g l a x.
Proof.
move=> hkl; rewrite /g.
have hNum : r k <= r l by rewrite ler_nat.
have hDelta : delta l <= delta k by rewrite (@lef_pV2 R _ _ (rpos l) (rpos k)).
have hMax := le_max2 hDelta (lexx (u (a + x))).
have hInv : (Order.max (delta k) (u (a + x)))^-1 <=
    (Order.max (delta l) (u (a + x)))^-1.
  by rewrite (@lef_pV2 R _ _ (mxpos k (a + x)) (mxpos l (a + x))).
have hInv0 : 0 <= (Order.max (delta k) (u (a + x)))^-1.
  by rewrite invr_ge0; exact: ltW (mxpos k (a + x)).
have hPow := power_mono d hInv0 hInv.
have /andP [hU0 _] := federer_4_2_6_weight_bounds d (a + x).
have hMul := ler_wpM2r hU0 hNum.
have hRamp : Order.min 1 (Order.max 0 (r k * u (a + x) - 1)) <=
    Order.min 1 (Order.max 0 (r l * u (a + x) - 1)).
  apply: (le_min2 (lexx 1)); apply: (le_max2 (lexx 0)).
  exact: (lerD hMul (lexx (-1 : R))).
have /andP [hRamp0 _] := ramp_range k (a + x).
apply: le_trans (ler_wpM2r hRamp0 hPow) _.
exact: (ler_wpM2l (exprn_ge0 d (le_trans hInv0 hInv)) hRamp).
Qed.

(** Source for [nu_deformation_weight_profile_zero]: a cutoff of
    the translated weight ignores its small sublevel set, as
    required for the truncated operations of 4.2.2, p. 397,
    in the deformation modulo nu, 4.2.26, p. 431. *)
Lemma nu_deformation_weight_profile_zero k a x :
  u (a + x) <= delta k -> g k a x = 0.
Proof.
move=> hSmall; have hMul := ler_wpM2l (ltW (rpos k)) hSmall.
rewrite mulfV ?(gt_eqF (rpos k)) // in hMul.
have hRamp : r k * u (a + x) - 1 <= 0 by rewrite subr_le0.
by rewrite /g (max_l hRamp) (min_r (@ler01 R)) mulr0.
Qed.

(** Source for [nu_deformation_weight_profile_eventual]: at any
    positive weight point the compact cutoff profile eventually
    gives the full power in Federer 4.2.7, p. 404. This supplies
    convergence from below for the variation in 4.2.26, p. 431. *)
Lemma nu_deformation_weight_profile_eventual a x :
  0 < u (a + x) -> exists k, (g k a x)%:E = w (a + x).
Proof.
move=> hU.
have hHalf : 0 < u (a + x) / 2 by rewrite divr_gt0 //; lra.
have [k hk] := positive_reciprocal_nat_small hHalf.
have hTwo : 2 * delta k <= u (a + x).
  have hTwoPos : (0 : R) < 2 by lra.
  have hD := ler_wpM2r (ltW hTwoPos) (ltW hk).
  rewrite divfK ?(gt_eqF hTwoPos) // in hD.
  by rewrite mulrC.
have hDelta : delta k <= u (a + x).
  have hLe : delta k + 0 <= delta k + delta k.
    by rewrite lerD2l; exact: ltW (dpos k).
  have eTwo : 2 * delta k = delta k + delta k by ring.
  rewrite addr0 -eTwo in hLe.
  exact: le_trans hLe hTwo.
have hMul := ler_wpM2l (ltW (rpos k)) hTwo.
rewrite mulrCA mulfV ?(gt_eqF (rpos k)) // mulr1 in hMul.
have hOne : 1 <= r k * u (a + x) - 1 by rewrite lerBrDl; exact: hMul.
exists k; rewrite /g (max_r hDelta) (max_r (le_trans ler01 hOne))
  (min_l hOne) mulr1 exprVn /w /cubical_weight_power.
by rewrite gt_eqF.
Qed.
End NuDeformationWeightedConvergenceCutoff.
