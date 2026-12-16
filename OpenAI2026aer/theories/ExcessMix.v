(** OpenAI (2026), Section 5.3.
    Combining two nonnegative squared distances. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessMix.
Variable R : realType.
Variables a b : R.

(** Source for [aer_excess_mix]: blueprint ex:new-multipliers.
    The harmonic mean divided by two is smooth whenever
    the two arguments do not vanish simultaneously. *)
Definition aer_excess_mix := b/(a+b)*a.
Local Notation M := aer_excess_mix.
Local Notation u := (a/(a+b)).
Local Notation v := (b/(a+b)).
Hypotheses (an : 0 <= a) (bn : 0 <= b) (pos : 0 < a+b).

(** Source for [aer_excess_mix_pair]: blueprint ex:new-multipliers. *)
Lemma aer_excess_mix_pair :
    [ /\ 0 <= u <= 1, 0 <= v <= 1, u+v = 1, v*a = M & u*b = M ].
Proof.
have un := divr_ge0 an (ltW pos).
have vn := divr_ge0 bn (ltW pos).
have eqn : u+v = 1 by rewrite -mulrDl mulfV ?(gt_eqF pos).
split=> //; try by apply/andP; split; lra.
by rewrite /aer_excess_mix; ring.
Qed.

(** Source for [aer_excess_mix_size]: blueprint ex:new-multipliers. *)
Lemma aer_excess_mix_size : [ /\ 0 <= M, M <= a & M <= b ].
Proof.
have [/andP[un u1] /andP[vn v1] _ e1 e2] := aer_excess_mix_pair.
split; first exact (mulr_ge0 vn an).
- exact (ler_piMl an v1).
by rewrite -e2; exact (ler_piMl bn u1).
Qed.

(** Source for [aer_excess_mix_square]: blueprint eq:ex:multiplier-bounds.
    Squaring each coefficient before taking the weighted
    sum gives exactly the new height multiplier. *)
Lemma aer_excess_mix_square : v^+2*a+u^+2*b = M.
Proof.
have [_ _ eqn e1 e2] := aer_excess_mix_pair.
by rewrite !expr2 -[(v*v)*a]mulrA -[(u*u)*b]mulrA e1 e2
  -mulrDl addrC eqn mul1r.
Qed.

(** Source for [aer_excess_mix_scale]: blueprint eq:ex:multiplier-bounds. *)
Lemma aer_excess_mix_scale : M = u*v*(a+b).
Proof.
by rewrite /aer_excess_mix [u*v]mulrC -[v*u*(a+b)]mulrA divfK ?(gt_eqF pos).
Qed.

(** Source for [aer_excess_mix_lower]: blueprint eq:ex:moment.
    The reciprocal contributions add. The lower bound
    loses only one unit at each step. *)
Theorem aer_excess_mix_lower c r :
    r <= c*a -> r <= b -> r <= (c+1)*M.
Proof.
move=> ra rb.
have [/andP[un _] /andP[vn _] sum _ e2] := aer_excess_mix_pair.
have hi := lerD (ler_wpM2l vn ra) (ler_wpM2l un rb).
rewrite -mulrDl addrC sum mul1r [v*(_*_)]mulrCA e2 in hi.
by rewrite mulrDl mul1r.
Qed.

(** Source for [aer_excess_mix_weight]: blueprint eq:ex:multiplier-bounds.
    If the first input is much smaller than the second,
    the coefficient of the second input is small. *)
Lemma aer_excess_mix_weight e : 0 <= e -> a <= e*b -> u <= e.
Proof.
move=> en le; rewrite ler_pdivrMr //.
by apply: (le_trans le); apply: (ler_wpM2l en); rewrite lerDr.
Qed.

(** Source for [aer_excess_mix_derivative]: blueprint ex:new-multipliers.
    This formula extends across the zero of either input. *)
Lemma aer_excess_mix_derivative x y :
    (y-v*(x+y))/(a+b)*a+v*x = v^+2*x+u^+2*y.
Proof.
have [_ _ eqn _ _] := aer_excess_mix_pair.
have id : (y-v*(x+y))/(a+b)*a = u*(y-v*(x+y)) by ring.
rewrite id.
have eqv : v = 1-u by apply/eqP; rewrite eq_le; apply/andP; split; lra.
by rewrite eqv; ring.
Qed.
End ExcessMix.
