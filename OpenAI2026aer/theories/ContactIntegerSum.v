(** OpenAI (2026), Lemma 4.1. Identify a symmetric
    Gaussian limit with the nonnegative sum over all integers
    in the sense of Federer (1969), 2.1.1. *)
From mathcomp Require Import all_boot all_order all_algebra
  finmap boolp cardinality functions classical_sets reals constructive_ereal topology
  ereal normedtype ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport
  NonnegativeSumRestriction NonnegativeSumContinuity ExtendedRealOrderLimit
  ExtendedIncreasingLimitSupremum RealErrorOrderLimit.
From OpenAI2026aer Require Import ContactSeries ContactScalar ContactLattice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegerSum.
Variable R : realType.
Local Notation G := (@aer_contact_scalar R).
Local Notation sum := (@nonnegative_sum R int).

Local Fixpoint indices (n : nat) : set int :=
  if n is m.+1 then (indices m `|` [set Posz m.+1]) `|` [set Negz m]
  else [set 0].

Local Lemma inside n z : indices n z -> (absz z <= n)%N.
Proof.
elim: n z=> [|n ih] z /=.
- by move=> ->.
- move=> [[hz|->]|->] //; exact (leq_trans (ih _ hz) (leqnSn n)).
Qed.

Local Lemma nested n m : (n <= m)%N -> indices n `<=` indices m.
Proof.
elim: m=> [|m ih].
- by rewrite leqn0=> /eqP->.
- rewrite leq_eqVlt; case/orP=> [/eqP->|]; first by [].
  by rewrite ltnS=> h z hz; left; left; exact (ih h z hz).
Qed.

Local Lemma covered z : exists n, indices n z.
Proof.
case: z=> [[|m]|m].
- by exists 0%N.
- exists m.+1; by left; right.
- exists m.+1; by right.
Qed.

Local Lemma adjoin (A : set int) (z : int) (g : int -> \bar R) :
    (forall i, (0 <= g i)%E) -> ~ A z ->
    sum (A `|` [set z]) g = (sum A g + g z)%E.
Proof.
move=> pos out.
have e1 : (A `|` [set z]) `&` A = A.
  apply/seteqP; split=> i.
  - by move=> [_ h].
  - by move=> ai; split; first left.
have e2 : (A `|` [set z]) `\` A = [set z].
  apply/seteqP; split=> i.
  - move=> [[ai|eq] na]; first by exfalso; exact (na ai).
    exact eq.
  - by move=> ->; split; first right.
rewrite (@nonnegative_sum_split R int _ A g (fun i _ => pos i))
  e1 e2 nonnegative_sum_singleton //.
Qed.

Variables l x s : R.
Local Notation S := (@aer_contact_symmetric R l).
Let g (z : int) := (G (x + z%:~R * l) s)%:E.
Hypothesis sp : 0 < s.

Local Lemma symmetric n : sum (indices n) g = (S n x s)%:E.
Proof.
have pos i : (0 <= g i)%E.
  rewrite /g lee_fin; exact (ltW (@aer_contact_scalar_positive R _ _ sp)).
elim: n=> [|n ih].
- rewrite /= nonnegative_sum_singleton // /g mulr0z mul0r addr0.
  by rewrite aer_contact_symmetric_zero.
have fresh : ~ indices n (Posz n.+1).
  by move=> h; have := inside h; rewrite absz_nat ltnn.
have after : ~ (indices n `|` [set Posz n.+1]) (Negz n).
  move=> [h|h]; last by discriminate h.
  have no : (n.+1 <= n)%N := @inside n _ h.
  by rewrite ltnn in no.
change (sum ((indices n `|` [set Posz n.+1]) `|` [set Negz n]) g =
  (S n.+1 x s)%:E).
have cast : ((Posz n.+1)%:~R : R) = n.+1%:R by [].
rewrite (adjoin pos after) (adjoin pos fresh) ih /g NegzE intrN
  cast mulNr aer_contact_symmetric_next !EFinD.
by [].
Qed.

(** Source for [aer_contact_integer_sum]: blueprint ct:new-kernels.
    The finite symmetric intervals exhaust the integers.
    Uniqueness of the extended order limit identifies the sum. *)
Theorem aer_contact_integer_sum (b : R) :
    aer_contact_limit (fun i => S i x s) b ->
    sum setT (fun z => (G (x + z%:~R * l) s)%:E) = b%:E.
Proof.
move=> cv.
have h := @nonnegative_sum_increasing_limit R int setT indices g
  nested (fun _ => subsetT _) (fun z _ => covered z).
have eq : (fun i => sum (indices i) g) = (fun i => (S i x s)%:E).
  by apply: funext=> i; exact: symmetric.
rewrite eq in h.
exact (extended_order_limit_unique h.2
  (@real_error_extended_order_limit R _ _ cv)).
Qed.
End IntegerSum.
