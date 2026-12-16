(** OpenAI (2026), Section 5. The constants for the clipped moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed EuclideanBallVolume.
From OpenAI2026aer Require Import SignedExcessRates ExcessDomainScalar
  ExcessRegularTime NearHitGaussian ExcessConfigurationScale ChargeKernel
  ExcessVerticalPrice ExcessCoverTolerance ExcessGeometricTotal
  FluxMomentScale SignedGaussian SignedGaussianUniform.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessConstants.
Variable R : realType.
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Variables (n m q : nat) (k kappa A0 C1 : R) (Cb : R -> R) (C2 L0 : R).
Local Notation Jm := (pow (2*pi) (-(m%:R/2))).
Local Notation Hm := (Jm*exp0 (-(9/2))).
Local Notation Lm := (q%:R*2^+m : R).
Local Notation B3 := (L0*pow 2 (10-2)).
Local Notation G1 := (@aer_excess_configuration_cost R m L0).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation P2 := ((2:R)*64^+m).
Local Notation H2 := (low*Hm).
Local Notation degree := ((3* m+30)*7+2)%N.

(** Source for [aer_excess_constants]: blueprint ex:barrier
    and ex:bands. Choose the integer exponent after
    the comparison constants. It fixes both the
    initial allowance and the spacing of the bands. *)
Record aer_excess_constants
    (tg b beta p3 g0 C3 M3 h2 C4 d3 : R) (k0 : nat) : Prop := {
  aer_excess_constants_gaussian : @aer_signed_gaussian R m B3 tg;
  aer_excess_constants_vertical : @aer_excess_vertical_budget R m n k C2 b;
  aer_excess_constants_exponents :
    [ /\ 2 < p3 <= 3, m%:R*(1/2-1/p3) < 1, 0 < beta, beta < 1/2 & m%:R*beta < 1 ];
  aer_excess_constants_decay : [ /\ 0 < g0, 4*g0 <= 1, 4*g0 <= beta & 2*g0 <= kappa ];
  aer_excess_constants_lists :
    [ /\ 0 <= M3, G1 <= M3, 0 < h2, 3*(C1*Num.sqrt M3) <= h2 &
      8*P2*q.+1%:R < H2*(h2/2)^+2 ];
  aer_excess_constants_rough : 2* `|Cb beta|+h2+8*C1+320*q%:R <= C3;
  aer_excess_constants_split :
    [ /\ 0 <= d3, 4*h2 <= d3 & 36+(640*q%:R+2*(h2+8*C1)+32) <= d3 ];
  aer_excess_constants_merge :
    [ /\ 0 <= C4, 2*q.+1%:R <= C4 & 2*(Lm+B3) <= C4 ];
  aer_excess_constants_size : (degree <= k0)%N /\ 3*C4+2*d3 <= (k0+k0).+1%:R
}.

(** Source for [aer_excess_constants_exist]: blueprint
    ex:initialization and eq:ex:band-spacing. All
    constants precede the choice of a small power. *)
Theorem aer_excess_constants_exist :
    0 <= k -> 0 < kappa -> 0 < A0 -> 1 <= C2 ->
    exists tg b beta p3 g0 C3 M3 h2 C4 d3 k0,
      aer_excess_constants tg b beta p3 g0 C3 M3 h2 C4 d3 k0.
Proof.
move=> kn kp ap c2.
have [tg [_ gauss]] := @aer_signed_gaussian_uniform R m B3.
have [b budget] := @aer_excess_vertical_budget_exists R m n k C2 kn c2.
have [p3 [range0 high]] := @aer_flux_moment_range R m.
pose beta : R := 1/(m%:R+3).
have mp := ler0n R m.
have mp3 : (0:R) < m%:R+3 by lra.
have bp : 0 < beta by rewrite /beta divr_gt0.
have half : beta < 1/2 by rewrite /beta ltr_pdivrMr //; lra.
have dim : m%:R*beta < 1 by rewrite /beta mulrA mulr1 ltr_pdivrMr //; lra.
pose g0 := Num.min (beta/4) (kappa/2).
have gp : 0 < g0 by rewrite /g0 lt_min !divr_gt0 ?ltr0n.
have gb : g0 <= beta/4 by rewrite /g0 ge_min lexx.
have gk : g0 <= kappa/2 by rewrite /g0 ge_min lexx orbT.
pose M3 := Num.max 0 G1.
have mn : 0 <= M3 by rewrite /M3 le_max lexx.
have cost : G1 <= M3 by rewrite /M3 le_max lexx orbT.
have lp : 0 < low := mulr_gt0 (ltac:(by rewrite invr_gt0) : 0 < A0^-1)
  (euclidean_unit_ball_volumeE R m).2.
have hp : 0 < H2 := mulr_gt0 lp (mulr_gt0 (@aer_charge_normalisation R m)
  (real_exponential_positive laws _)).
have [h2 [pos cover enough]] := @aer_excess_cover_constants R (C1*Num.sqrt M3)
  P2 H2 q hp.
pose C3 := 2* `|Cb beta|+h2+8*C1+320*q%:R.
pose d3 := Num.max (4*h2) (36+(640*q%:R+2*(h2+8*C1)+32)).
have dh : 4*h2 <= d3 by rewrite /d3 le_max lexx.
have dd : 36+(640*q%:R+2*(h2+8*C1)+32) <= d3 by rewrite /d3 le_max lexx orbT.
have dn := le_trans (mulr_ge0 (ler0n R 4) (ltW pos)) dh.
pose C4 := Num.max (2*q.+1%:R) (2*(Lm+B3)).
have cc : 2*q.+1%:R <= C4 by rewrite /C4 le_max lexx.
have cn := le_trans (mulr_ge0 (ler0n R 2) (ler0n R q.+1)) cc.
have cm : 2*(Lm+B3) <= C4 by rewrite /C4 le_max lexx orbT.
pose R0 : R := Num.max degree%:R (3*C4+2*d3).
have lo : degree%:R <= R0 by rewrite /R0 le_max lexx.
have hi : 3*C4+2*d3 <= R0 by rewrite /R0 le_max lexx orbT.
pose k0 := Num.Def.archi_bound R0.
have cap : R0 <= k0%:R := ltW (archi_boundP (le_trans (ler0n R degree) lo)).
exists tg,b,beta,p3,g0,C3,M3,h2,C4,d3,k0; constructor.
- exact gauss.
- exact budget.
- by split.
- have part : 4*g0 <= beta by rewrite mulrC -ler_pdivlMr ?ltr0n.
  have kk : 2*g0 <= kappa by rewrite mulrC -ler_pdivlMr ?ltr0n.
  split=> //; apply: (le_trans part); apply: (le_trans (ltW half)).
  by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
- by split.
- exact (lexx _).
- by split.
- by split.
split; first by rewrite -(@ler_nat R); exact (le_trans lo cap).
apply: (le_trans (le_trans hi cap)); by rewrite ler_nat; exact (leq_trans (leq_addr k0 k0) (leqnSn _)).
Qed.
End ExcessConstants.
