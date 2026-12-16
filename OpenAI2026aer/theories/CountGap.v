(** OpenAI (2026), Lemma 2.5. Separation of the possible
    integer counts and identification by a normalised average. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CountGap.
Variable R : realType.

(** Source for [aer_count_gap]: blueprint lt:scalar.
    Distinct nonnegative integers differ by at least one. *)
Lemma aer_count_gap (p q : nat) :
  p <> q -> 1 <= `|(p%:R : R) - q%:R|.
Proof.
move=> ne.
have order (i j : nat) : (i < j)%N -> 1 <= `|(j%:R : R) - i%:R|.
  move=> ij; apply: (le_trans _ (ler_norm _)).
  by rewrite lerBrDl natr1 ler_nat.
case: (ltngtP p q)=> pq; first by rewrite distrC; exact (order _ _ pq).
- exact (order _ _ pq).
by case: ne.
Qed.

(** Source for [aer_count_identification]: blueprint lt:scalar.
    A count at distance at most one eighth from the centre
    is the only one at distance at most one half. *)
Lemma aer_count_identification (c : R) (p q : nat) :
  `|p%:R-c| <= 1/2 -> `|q%:R-c| <= 1/8 -> p = q.
Proof.
move=> pc qc.
apply: contrapT=> ne.
have tri := ler_normD (p%:R-c) (c-q%:R).
rewrite addrA subrK (distrC c) in tri.
have := le_trans (aer_count_gap ne) (le_trans tri (lerD pc qc)).
by lra.
Qed.

(** Source for [aer_count_by_average]: blueprint lt:scalar.
    The two errors of the prescribed test are measured from
    the target integer and from the centre of the weak estimate. *)
Lemma aer_count_by_average (c b : R) (q Q : nat) :
  `|q%:R-c| <= 1/8 -> `|b-c| <= 1/4 -> `|b-Q%:R| <= 1/4 -> q = Q.
Proof.
move=> qc bc bQ; symmetry; apply: (aer_count_identification _ qc).
have tri := ler_normD (Q%:R-b) (b-c).
rewrite addrA subrK (distrC Q%:R b) in tri.
apply: (le_trans tri); apply: (le_trans (lerD bQ bc)).
by clear qc bc bQ tri; lra.
Qed.

(** Source for [aer_count_centre_error]: blueprint eq:lt:count-exception.
    Apply the weak estimate at half the distance from the
    selected integer to the centre. This also covers zero cost. *)
Lemma aer_count_centre_error (W B t : R) :
  0 <= t -> 0 <= B -> 16*B < W ->
  (0 < t -> W <= 2*B+B/(t/2)) ->
  t * W <= 4*B.
Proof.
move=> tn bn small weak.
case: (ltP 0 t)=> tp; last first.
- have zero : t = 0 by apply/eqP; rewrite eq_le tp tn.
  rewrite zero mul0r; exact (mulr_ge0 (ler0n R 4) bn).
have pos : 0 < t/2 by rewrite divr_gt0 // ltr0n.
have upper : W-2*B <= B/(t/2) by move: (weak tp); lra.
rewrite ler_pdivlMr // in upper.
have h : W/2 <= W-2*B by lra.
have := le_trans (ler_wpM2r (ltW pos) h) upper.
by nra.
Qed.
End CountGap.
