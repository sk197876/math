(** Menne (2013), Theorem 3.4, pp. 723–724.
    The second reduction absorbs the near-identity term in the
    interior estimate using the finite ball covering of Simon. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealPower RealPowerContinuity.
From Simon1997 Require Import BallAbsorption.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorAbsorption.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hX).
Local Notation X := (inner_metric_space hX).
Local Notation B a r := [set x : X | N (x-a) < r].

(** Source for [menne_3_4_interior_absorption]: the second
    reduction in the proof of Menne 3.4. The exponent k is
    m+1-m/p. The local input is the estimate obtained by writing
    the near-identity perturbation as a divergence load. *)
Theorem menne_3_4_interior_absorption (k C : R) :
  0 < k -> 0 < C ->
  exists epsilon Gamma : R, 0 < epsilon /\ 0 < Gamma /\
  forall (a : X) (r : R) (S : set X -> R) delta A T,
    0 < r -> 0 <= delta <= epsilon -> 0 <= A -> 0 <= T ->
    (forall U, U `<=` B a r -> 0 <= S U) ->
    (forall U V, U `<=` V -> V `<=` B a r -> S U <= S V) ->
    (forall (I : finType) (xs : I -> X) (s : R) b t,
      B b t `<=` B a r -> (forall i, B (xs i) s `<=` B a r) ->
      B b t `<=` \bigcup_i B (xs i) s ->
      S (B b t) <= \sum_i S (B (xs i) s)) ->
    (forall b s, 0 < s <= r -> B b s `<=` B a r ->
      real_power s k * S (B b (s/2)) <=
      C*(delta*(real_power s k*S (B b s))+A+real_power s k*T)) ->
    S (B a (r/2)) <= Gamma*(real_power r (-k)*A+T).
Proof.
move=> hk hC.
have hHalf0 : 0 < (1/2:R) := divr_gt0 (@ltr01 R) (@ltr0n R 2).
have hHalf : 0 < (1/2:R) <= 1/2 by rewrite hHalf0 lexx.
have [e [K [he [hK hSimon]]]] := @simon_4_ball_half_absorption R m (1/2) k hHalf hk.
pose epsilon := e/C.
pose Gamma := K*C.
have he0 := (andP he).1.
exists epsilon,Gamma; split; first by rewrite /epsilon divr_gt0.
split; first exact: mulr_gt0 hK hC.
move=> a r S delta A T hr /andP [hd0 hd1] hA hT hS0 hMon hSub hLocal.
pose power := real_power r k.
pose E := C*(A+power*T).
have hp : 0 < power := real_power_strictly_positive _ hr.
have hE : 0 <= E := mulr_ge0 (ltW hC) (addr_ge0 hA (mulr_ge0 (ltW hp) hT)).
have hDelta : 0 <= C*delta <= e.
  apply/andP; split; first exact: mulr_ge0 (ltW hC) hd0.
  have h := @ler_wpM2l R C (ltW hC) _ _ hd1.
  by rewrite /epsilon [C*(e/C)]mulrC divfK ?gt_eqF in h.
have hCover b s (hs : 0<s<=r) (hB : B b s `<=` B a r) :
    real_power s k*S (B b ((1/2)*s)) <= (C*delta)*(real_power s k*S (B b s))+E.
  have hHalfRad : (1/2:R)*s = s/2 by ring.
  rewrite hHalfRad; apply: le_trans (hLocal b s hs hB) _.
  have hPow := real_power_monotone (ltW (andP hs).1) (andP hs).2 hk.
  have hLoad := @ler_wpM2r R T hT _ _ hPow.
  have h := @ler_wpM2l R C (ltW hC) _ _
    (lerD (lexx (delta*(real_power s k*S (B b s))+A)) hLoad).
  refine (le_trans h _).
  have eLocal : C*(delta*(real_power s k*S (B b s))+A+power*T) =
      (C*delta)*(real_power s k*S (B b s))+E by rewrite /E; ring.
  by rewrite eLocal.
have hR : 0<r<=r by rewrite hr lexx.
have hAbs := hSimon (B a r) r S (C*delta) E hDelta hE hS0 hMon hSub hCover
  a r hR (fun _ hx=>hx).
have hp0 : power != 0 := lt0r_neq0 hp.
have eR : power*(Gamma*(real_power r (-k)*A+T)) = K*E.
  rewrite real_power_negative_exponent // -/power /Gamma /E.
  have hRHS : power*(K*C*(power^-1*A+T)) =
    K*C*((power*power^-1)*A+power*T) by ring.
  by rewrite hRHS mulfV // mul1r mulrA.
by rewrite -(ler_pM2l hp) eR; exact hAbs.
Qed.
End InteriorAbsorption.
