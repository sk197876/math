(** OpenAI (2026), Section 5.4. The mass and root bounds at the threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates ExcessAdjusted ExcessInitialSize.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessInitialBall.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables (m k : nat) (P F : R).
Local Notation a := (F^+2).
Local Notation N := (3* m+30)%N.
Local Notation B := (P^+N).
Local Notation M := (P^+k).
Hypotheses (fp : 1 <= F) (cap : F <= P) (large : 8 <= P).


Variables (l s : R).
Local Notation r := (l*(2*a*s)).
Local Notation X := ((l*s)^+m).
Local Notation J := (s^+2*E (-a)).
Local Notation d := (E (-@aer_excess_adjusted R a)).
Hypotheses (lp : 0 < l) (sp : 0 < s) (d1 : d <= 1).

(** Source for [aer_excess_initial_ball]: blueprint ex:initialization.
    The mass and volume use the same fixed normalisation. *)
Theorem aer_excess_initial_ball (q H v w : R) :
    0 <= q -> 1+q*H <= P -> v <= H*r^+m ->
    w <= d*(r/2)^+m+q*v ->
    [ /\ 0 < r, 0 < X, r^+m <= B*X & w <= B*X ].
Proof.
move=> qn cost volume weight.
have xp := exprn_gt0 m (mulr_gt0 lp sp).
have ap := exprn_gt0 2 (lt_le_trans ltr01 fp).
have rp := mulr_gt0 lp (mulr_gt0 (mulr_gt0 (ltr0n R 2) ap) sp).
have [big first scaled price last] := @aer_excess_initial_size R m P F fp cap large.
have id : r^+m = (2*a)^+m*X by rewrite [l*(2*a*s)]mulrCA exprMn.
split=> //.
- by rewrite id; exact (ler_wpM2r (ltW xp) scaled).
have np := ltW (divr_gt0 rp (ltr0n R 2)).
have part : d*(r/2)^+m <= r^+m.
  apply: (le_trans (ler_piMl (exprn_ge0 _ np) d1)).
  by apply: (lerXn2r m np (ltW rp)); lra.
apply: (le_trans weight); apply: (le_trans (lerD part (ler_wpM2l qn volume))).
have eqn : r^+m+q*(H*r^+m) = (1+q*H)*r^+m by ring.
rewrite eqn; apply: (le_trans (ler_wpM2r (exprn_ge0 _ (ltW rp)) cost)).
by rewrite id mulrA; exact (ler_wpM2r (ltW xp) price).
Qed.

(** Source for [aer_excess_initial_root]: blueprint
    eq:ex:rough-height and ex:initialization. *)
Theorem aer_excess_initial_root (C : R) :
    l^-1*(C*r*Num.sqrt d) = 2*C*a^+9*Num.sqrt J.
Proof.
have ap := exprn_gt0 2 (lt_le_trans ltr01 fp).
rewrite (aer_excess_adjusted_radius ap) (@sqrtrM R _ _ (sqr_ge0 s))
  sqrtr_sqr (gtr0_norm sp) [a^+9]exprS.
by field; rewrite gt_eqF.
Qed.
End ExcessInitialBall.
