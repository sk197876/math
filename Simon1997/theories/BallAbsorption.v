(** Simon (1997), Section 4, pp. 398–399, absorption lemma.
    The half-ball case for Euclidean balls. The scaled supremum
    and the finite covering are the ones in the printed proof. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealPower.
From Simon1997 Require Import BallCover.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallAbsorption.
Variables (R : realType) (n : nat).
Local Notation hN := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hN).
Local Notation X := (inner_metric_space hN).
Local Notation B a r := [set x : X | N (x-a) < r].
Variables (theta k : R).
Local Notation w r := (real_power r k).

(** Source for [simon_4_ball_half_absorption]: Simon (1997), Section 4,
    pp. 398–399. The family of admissible balls has a common radius
    cap. On a bounded Euclidean ball the cap can be its radius. *)
Theorem simon_4_ball_half_absorption :
  0 < theta <= 1/2 -> 0 < k ->
  exists epsilon C : R, 0 < epsilon < 1 /\ 0 < C /\
  forall (U : set X) rho (S : set X -> R) e E,
    0 <= e <= epsilon -> 0 <= E ->
    (forall A, A `<=` U -> 0 <= S A) ->
    (forall A D, A `<=` D -> D `<=` U -> S A <= S D) ->
    (forall (I : finType) (centres : I -> X) (s : R) a r,
      B a r `<=` U -> (forall i, B (centres i) s `<=` U) ->
      B a r `<=` \bigcup_i B (centres i) s ->
      S (B a r) <= \sum_i S (B (centres i) s)) ->
    (forall a r, 0 < r <= rho -> B a r `<=` U ->
      w r * S (B a (theta*r)) <= e * (w r * S (B a r)) + E) ->
    forall a r, 0 < r <= rho -> B a r `<=` U ->
      w r * S (B a (r/2)) <= C * E.
Proof.
move=> /andP [ht0 ht1] hk.
pose beta := theta/2/2.
have hb : 0 < beta by rewrite /beta !divr_gt0 ?ltr0n.
have hHalf0 : 0 < (1/2:R) := divr_gt0 (@ltr01 R) (@ltr0n R 2).
have hHalf1 : (1/2:R) < 1 by lra.
have hHalf : 0 < (1/2:R) < 1 by rewrite hHalf0 hHalf1.
have [I hCover] := @simon_4_uniform_ball_cover R n (1/2) beta hHalf hb.
pose P := w (2:R).
pose A := P*P.
pose K := 1+#|I|%:R*A.
have h2 : (0:R) < 2 := ltr0n R 2.
have hP : 0 < P := real_power_strictly_positive _ h2.
have hA : 0 <= A := mulr_ge0 (ltW hP) (ltW hP).
have hK1 : 1 <= K by rewrite /K lerDl; exact: mulr_ge0 (ler0n R _) hA.
have hK : 0 < K := lt_le_trans ltr01 hK1.
pose epsilon := (1/2)/K.
have hEpsilon : 0 < epsilon < 1.
  apply/andP; split.
  - by rewrite /epsilon !divr_gt0 ?ltr0n.
  rewrite /epsilon (ltr_pdivrMr _ _ hK) [1*K]mul1r.
  exact: lt_le_trans hHalf1 hK1.
exists epsilon,(2*K); split; first exact hEpsilon.
split; first exact: mulr_gt0 h2 hK.
move=> U rho S e E /andP [he0 he1] hE hS0 hMon hSub hLocal a r hr hIn.
pose Good x s := (0<s<=rho) /\ B x s `<=` U.
pose values := [set q : R | exists x s, Good x s /\ q = w s*S (B x (s/2))].
pose Q := sup values.
have hSeed : values (w r*S (B a (r/2))) by exists a,r.
have hNe : nonempty values by exists (w r*S (B a (r/2))).
have hRadius x s t : s<=t -> B x s `<=` B x t.
  by move=> hst y hy; exact: lt_le_trans hy hst.
have hHalfLe (s : R) : 0<s -> s/2<=s by move=> hs; lra.
have hHalfPos (s : R) : 0<s -> 0<s/2 by move=> hs; rewrite divr_gt0.
have hGoodHalf x s : Good x s -> Good x (s/2).
  move=> [/andP [hs hsr] hU]; split.
  - apply/andP; split; first exact: (@hHalfPos s hs).
    exact: le_trans (@hHalfLe s hs) hsr.
  exact: subset_trans (hRadius _ _ _ (@hHalfLe s hs)) hU.
have hUpper : has_ubound values.
  exists (w rho * S U)=> t [x [s [[/andP [hs hsr] hU] ->]]].
  have hWide := subset_trans (hRadius _ _ _ (hHalfLe s hs)) hU.
  exact: ler_pM (real_power_nonnegative _ _) (hS0 _ hWide)
    (real_power_monotone (ltW hs) hsr hk) (hMon _ _ hWide (fun _ hx => hx)).
have hQ0 : 0 <= Q.
  apply: le_trans _ (ub_le_sup hUpper hSeed).
  exact: mulr_ge0 (real_power_nonnegative _ _)
    (hS0 _ (subset_trans (hRadius _ _ _ (hHalfLe r (andP hr).1)) hIn)).
have hQ x s : Good x s -> w s*S (B x (s/2)) <= Q.
  move=> hs; apply: (ub_le_sup hUpper); by exists x,s.
have hWeightHalf s (hs : 0<s) : w s = P*w (s/2).
  have hEq : s = 2*(s/2) by rewrite mulrC divfK ?gt_eqF.
  rewrite {1}hEq /P.
  exact: (@real_power_product R 2 (s/2) k (ltW h2) (ltW (hHalfPos s hs))).
have hScaled x s (hs : Good x s) :
    w (s/2) * S (B x (theta*(s/2))) <= e*Q+E.
  have hsh := hGoodHalf x s hs.
  have hs0 := (andP hs.1).1.
  have h := hLocal x (s/2) hsh.1 hsh.2.
  have hW : w (s/2)*S (B x (s/2)) <= Q.
    apply: le_trans _ (hQ x s hs).
    apply: (@ler_wpM2r R _ (hS0 _ hsh.2)).
    exact: real_power_monotone (ltW (hHalfPos s hs0)) (hHalfLe s hs0) hk.
  exact: le_trans h (lerD (@ler_wpM2l R e he0 _ _ hW) (lexx E)).
have hPos : 0 <= e*Q+E := addr_ge0 (mulr_ge0 he0 hQ0) hE.
have hAll x s (hs : Good x s) : w s * S (B x (s/2)) <= K*(e*Q+E).
  have hs0 := (andP hs.1).1.
  have [centres [hOuter hCov]] := hCover x s hs0.
  have hOne : (1:R) - 1/2 = 1/2 by lra.
  have hHalfRad : (1-(1/2:R))*s = s/2 by rewrite hOne; ring.
  rewrite hHalfRad in hOuter.
  have hAdmit i : Good (centres i) (s/2).
    split; first exact: (hGoodHalf x s hs).1.
    move=> z hz.
    apply: hs.2.
    exact: hOuter i z hz.
  have hCover' : B x (s/2) `<=` \bigcup_i B (centres i) (beta*s).
    have he : (1/2:R)*s = s/2 by ring.
    by rewrite he in hCov.
  have hEq : beta*s = theta*((s/2)/2) by rewrite /beta; ring.
  have hFits i : B (centres i) (beta*s) `<=` U.
    apply: subset_trans _ (hAdmit i).2.
    apply: hRadius.
    rewrite hEq.
    have hPosS : 0 < (s/2)/2 := hHalfPos (s/2) (hHalfPos s hs0).
    have ht : theta <= 1 := le_trans ht1 (ltW (andP hHalf).2).
    apply: le_trans _ (hHalfLe (s/2) (hHalfPos s hs0)).
    by move: (@ler_wpM2r R _ (ltW hPosS) _ _ ht); rewrite mul1r.
  have hxU := (hGoodHalf x s hs).2.
  have hSum := hSub I centres (beta*s) x (s/2) hxU hFits hCover'.
  have hScale : w s = A*w ((s/2)/2).
    by rewrite {1}(hWeightHalf s hs0) (hWeightHalf (s/2) (hHalfPos s hs0)) /A mulrA.
  have hSmall i : w s*S (B (centres i) (beta*s)) <= A*(e*Q+E).
    rewrite hEq hScale -mulrA.
    exact: (@ler_wpM2l R A hA _ _ (hScaled (centres i) (s/2) (hAdmit i))).
  have hTot : w s*S (B x (s/2)) <= \sum_(i : I) (A*(e*Q+E)).
    apply: le_trans (@ler_wpM2l R _ (real_power_nonnegative _ _) _ _ hSum) _.
    rewrite big_distrr.
    apply: ler_sum=> i _; exact: hSmall i.
  apply: le_trans hTot _.
  have hTerm : (\sum_(i : I) (A*(e*Q+E))) = (#|I|%:R*A)*(e*Q+E).
    rewrite sumr_const cardT.
    ring.
  rewrite hTerm.
  have hCoef : #|I|%:R*A <= K := ler_wpDl (@ler01 R) (lexx _).
  exact: (@ler_wpM2r R _ hPos _ _ hCoef).
have hQbound : Q <= K*(e*Q+E).
  apply: ge_sup hNe _.
  by move=> t [x [s [hs ->]]]; exact: hAll x s hs.
have hKE : K*e <= 1/2.
  have h := @ler_wpM2l R K (ltW hK) _ _ he1.
  by rewrite /epsilon [K*((1/2)/K)]mulrC divfK ?gt_eqF in h.
have hQhalf := @ler_wpM2r R Q hQ0 _ _ hKE.
have hEqK : K*(e*Q+E) = (K*e)*Q+K*E by ring.
rewrite hEqK in hQbound.
have hAbs : Q <= 2*K*E by lra.
exact: le_trans (hQ a r (conj hr hIn)) hAbs.
Qed.
End BallAbsorption.
