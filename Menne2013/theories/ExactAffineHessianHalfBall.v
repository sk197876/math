(** Menne (2013), Lemma 3.6, p. 725. Exhaust the original
    half-ball with the half-balls of strict interior radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology EuclideanLebesgueDimensions EuclideanBallVolume
  Hom HilbertFormCompactness FiniteCoordinates SphereIntegralParametric
  MeasureUP MeasureRestriction MeasureAlmostUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalScalarLpAlmostEquality RealPower RealPowerContinuity EllipticInwardBalls
  MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction RestrictedApproximateTangent.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevDerivativeUniqueness MollificationLpRestriction.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import InteriorLpExhaustion.
From Menne2013 Require Import InteriorCoordinateLpSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExactAffineHessianHalfBall.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation e := (@coordinate_basis R m).
Local Notation Wk a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation JJ := [the finType of ('I_m * 'I_k)%type].
Local Notation JJJ := [the finType of (JJ * 'I_m)%type].
Local Notation HessLen w := (fun x : X => \sum_(j : JJJ) `|w j.1.1 j.1.2 j.2 x|).


Local Lemma negative_power_upper_near (r t e : R) :
  0 < r -> 0 < t -> 0 < e -> exists delta, 0 < delta /\
  forall s, 0 < s -> `|s-r| < delta -> real_power s (-t) <= real_power r (-t)+e.
Proof.
move=> hr ht he.
pose v := real_power r t.
have hv : 0 < v := real_power_strictly_positive _ hr.
pose z := (v^-1+e)^-1.
have hVe : 0 < v^-1+e by rewrite addr_gt0 ?invr_gt0.
have hz : 0 < z by rewrite /z invr_gt0.
have hVinv : 0 < v^-1 by rewrite invr_gt0.
have hzv : z < v.
  by rewrite /z -[v in _ < v]invrK ltf_pV2 ?posrE // ltrDl.
have hPos : 0 < v-z by rewrite subr_gt0.
have [delta hd hBound] := @real_power_local_bound R r t (v-z) (ltW hr) ht hPos.
exists delta; split; first exact hd.
move=> s hs hsr.
have hs0 : `|r-s| < delta by rewrite -opprB normrN.
have h := hBound s (ltW hs) hs0.
have hzB : z < real_power s t.
  move: h; rewrite -/v ltr_norml=> /andP[_ h].
  lra.
rewrite !real_power_negative_exponent //.
have hOrd : (real_power s t)^-1 < z^-1.
  by rewrite ltf_pV2 ?posrE ?real_power_strictly_positive.
by move: (ltW hOrd); rewrite /z invrK.
Qed.

Theorem menne_3_6_exact_affine_hessian_half_ball (a : T) r p kappa C (F : X -> H) :
  0 < r -> 1 < p -> 0 < kappa -> 0 <= C ->
  (forall s, 0 < s -> s < r ->
    exists w : 'I_m -> 'I_k -> 'I_m -> X -> R,
      (forall i j d, L (B a s) p (w i j d) /\ Wk a s d (fun x => F x (e i) j) (w i j d)) /\
      N (B a (s/2)) p (HessLen w) <= C*real_power s (-kappa)) ->
  exists w : 'I_m -> 'I_k -> 'I_m -> X -> R,
    (forall i j d, L (B a (r/2)) p (w i j d) /\ Wk a (r/2) d (fun x => F x (e i) j) (w i j d)) /\
    N (B a (r/2)) p (HessLen w) <= C*real_power r (-kappa).
Proof.
move=> hr hp hk hC hEach.
have hr2 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have hr2R : r/2 < r by lra.
have [w [hW _]] := hEach (r/2) hr2 hr2R.
exists w; split; first exact hW.
pose W := B a (r/2).
have hHess W0 g : (forall i j d, L W0 p (g i j d)) -> L W0 p (HessLen g).
  move=> hg.
  exact: (@menne_3_6_interior_coordinate_abs_sum R T JJJ (mu W0) (hm W0) p
    (fun j => g j.1.1 j.1.2 j.2) (ltW hp) (fun j => hg j.1.1 j.1.2 j.2)).1.
have hFinal := hHess W w (fun i j d => (hW i j d).1).
have [d [hd [_ hSmall]]] := @elliptic_positive_radii_decrease R (r/2) hr2.
pose s i := r-d i.
have hs0 i : 0 < s i by have [hd0 hd1] := andP (hd i); rewrite /s; lra.
have hs1 i : s i < r by have [hd0 _] := andP (hd i); rewrite /s; lra.
have hSub t q : t <= q -> B a t `<=` B a q by move=> h x hx; exact: lt_le_trans hx h.
pose S i := B a (s i/2).
have hInvTwo : (0:R) <= (2:R)^-1 by rewrite invr_ge0 ler0n.
have hSW i : S i `<=` W := hSub _ _ (ler_wpM2r hInvTwo (ltW (hs1 i))).
have hSM0 i := @gt_ball_lebesgue_measurable R m a (s i/2).
have hSM i := @measure_restrict_measurable R T Leb W (S i) (hSM0 i).
have hR i : measure_restrict (mu W) (S i)=mu (S i).
  by rewrite measure_restrict_intersection setIidr ?hSW.
have hCov : measure_almost_everywhere (mu W) [set x : T | exists K, forall i, (K <= i)%N -> S i x].
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb W))=> x hx.
  have hg : 0 < r-2*NX (x-a).
    have h := hx; change (is_true (NX (x-a) < r/2)) in h.
    lra.
  have [K hK] := hSmall _ hg.
  exists K=> i hi.
  have hx0 := hK i hi.
  change (NX (x-a) < s i/2).
  by rewrite /s; lra.
have hBnd i : N (S i) p (HessLen w) <= C*real_power (s i) (-kappa).
  have [w1 [hW1 hN1]] := hEach (s i) (hs0 i) (hs1 i).
  have hS0 : 0 < s i/2 by rewrite divr_gt0 ?ltr0n.
  have hsHalf : s i/2 <= s i by have h := hs0 i; lra.
  have hsHalfR : s i/2 <= r/2 := ler_wpM2r hInvTwo (ltW (hs1 i)).
  have hW1' j q l := (@gt_ball_lp_restriction R m a p (s i/2) (s i) _ (ltW hp) hsHalf (hW1 j q l).1).1.
  have hW0' j q l := (@gt_ball_lp_restriction R m a p (s i/2) (r/2) _ (ltW hp) hsHalfR (hW j q l).1).1.
  pose mass := @euclidean_unit_ball_volume R m*(s i/2)^+m.
  have hMass : mu (S i) setT=mass%:E.
    rewrite /measure_restrict setIT.
    have eS : S i = [set x : T | `|x-a| < s i/2] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
    by rewrite eS euclidean_ball_measure.
  have hM0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hS0)).
  have hAlias j : measure_almost_everywhere (mu (S i)) [set x : T |
      w j.1.1 j.1.2 j.2 x=w1 j.1.1 j.1.2 j.2 x].
    have h0 := @giusti_10_3_weak_derivative_restrict R m (S i) W (hB a (s i/2)) (hB a (r/2))
      (hSW i) 1%N (gt_one_coordinate_multiindex j.2) _ _ (hW j.1.1 j.1.2 j.2).2.
    have h1 := @giusti_10_3_weak_derivative_restrict R m (S i) (B a (s i)) (hB a (s i/2)) (hB a (s i))
      (hSub _ _ hsHalf) 1%N (gt_one_coordinate_multiindex j.2) _ _ (hW1 j.1.1 j.1.2 j.2).2.
    exact: (@gt_7_22_weak_derivative_unique_lp R m 1%N (S i) (hB a (s i/2)) (hSM0 i) p mass
      (gt_one_coordinate_multiindex j.2) _ _ _ hp hM0 hMass h0 h1
      (hW0' j.1.1 j.1.2 j.2) (hW1' j.1.1 j.1.2 j.2)).
  have hAll := @measure_almost_everywhere_countable R T JJJ (mu (S i)) (hm (S i)) setT
    (fun j => [set x : T | w j.1.1 j.1.2 j.2 x=w1 j.1.1 j.1.2 j.2 x])
    (finite_set_countable (@finite_finset JJJ setT)) (fun j _ => hAlias j).
  have hEqual : measure_almost_everywhere (mu (S i)) [set x : T | HessLen w x = HessLen w1 x].
    apply: (@measure_almost_everywhere_mono R T (mu (S i)) (hm (S i)) _ _ _ hAll)=> x hx.
    apply: eq_bigr=> j _.
    by rewrite (hx j Logic.I).
  rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_norm_almost_equal R T
    (mu (S i)) (hm (S i)) p%:E _ _ (hHess (S i) w hW0') (hHess (S i) w1 hW1') hEqual).
  exact hN1.
have hEachLp i : total_scalar_lp (measure_restrict (mu W) (S i)) p%:E (HessLen w).
  rewrite hR.
  exact: (@gt_ball_lp_restriction R m a p (s i/2) (r/2) _ (ltW hp)
    (ler_wpM2r hInvTwo (ltW (hs1 i))) hFinal).1.
have hUpper e0 : 0 < e0 -> exists K, forall i, (K <= i)%N ->
    finite_total_scalar_lp_norm (measure_restrict (mu W) (S i)) p%:E (HessLen w) <=
      C*real_power r (-kappa)+e0.
  move=> he0.
  case: (eqVneq C 0)=> hC0.
  + exists 0%N=> i _; rewrite hR; apply: le_trans (hBnd i) _.
    by rewrite hC0 !mul0r add0r (ltW he0).
  have hCp : 0 < C by rewrite lt_neqAle eq_sym hC0 hC.
  have [delta [hdelta hPower]] := @negative_power_upper_near r kappa (e0/C) hr hk
    (divr_gt0 he0 hCp).
  have [K hK] := hSmall _ hdelta.
  exists K=> i hi; rewrite hR.
  apply: le_trans (hBnd i) _.
  have hh : `|s i-r| < delta.
    by rewrite /s addrAC subrr add0r normrN (ger0_norm (ltW (andP (hd i)).1)); exact: hK.
  have h := ler_wpM2l hC (hPower (s i) (hs0 i) hh).
  by rewrite mulrDr [C*(e0/C)]mulrC divfK ?gt_eqF in h.
exact (@menne_3_4_lp_exhaustion R T (mu W) (hm W) p S (HessLen w)
  (C*real_power r (-kappa)) (ltW hp) hSM hFinal.2.1 hCov hEachLp hUpper).2.
Qed.
End ExactAffineHessianHalfBall.
