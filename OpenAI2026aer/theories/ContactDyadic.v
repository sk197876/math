(** OpenAI (2026), proof of Proposition 4.3.
    Dyadic test scales counted from the bottom scale and
    listed from the largest to the smallest. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Dyadic.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variables a rho : R.

(** Source for [aer_contact_dyadic]: blueprint eq:ct:stopping-q.
    The same mesh suffices for the stopping tests and
    for the estimate on the bad centres. *)
Record aer_contact_dyadic (k : nat) (t : 'I_k -> R) : Prop := {
  (** Source for [aer_contact_dyadic_range]: eq:ct:stopping-q. *)
  aer_contact_dyadic_range : forall i, a <= t i <= rho;
  (** Source for [aer_contact_dyadic_order]: eq:ct:threshold-event. *)
  aer_contact_dyadic_order : forall i j : 'I_k, (j < i)%N -> t i < t j;
  (** Source for [aer_contact_dyadic_next]: eq:ct:contact-envelope. *)
  aer_contact_dyadic_next : forall i, 2*t i <= rho -> exists j, t j = 2*t i;
  (** Source for [aer_contact_dyadic_cover]: eq:ct:bad-total. *)
  aer_contact_dyadic_cover : forall s, a <= s <= rho ->
    exists i, t i <= s < 2*t i;
  (** Source for [aer_contact_dyadic_count]: eq:ct:threshold-probability. *)
  aer_contact_dyadic_count : k%:R <= 1+L (rho/a)/L 2
}.

Hypothesis ap : 0 < a.
Let two : (0 : R) < 2 := ltr0n R 2.
Let large : (1 : R) < 2 := ltr1n R 2.

Local Lemma radius (s : R) : a <= s ->
    exists i : nat, 2^+i*a <= s < 2^+i.+1*a /\
      i%:R <= L (s/a)/L 2.
Proof.
move=> sa.
have ge : 1 <= s/a by rewrite ler_pdivlMr // mul1r.
have pos := lt_le_trans ltr01 ge.
have logpos : 0 <= L (s/a).
  by rewrite -real_logarithm_one real_logarithm_order // ltr01.
have logtwo : 0 < L (2 : R).
  by rewrite -(real_logarithm_exponential laws 0)
    -(real_exponential_strict_order laws) !(real_exponential_logarithm laws)
    ?(real_exponential_zero laws) ?two ?ltr01.
have p := divr_ge0 logpos (ltW logtwo).
have /andP[lo hi] := truncn_itv p.
pose i := Num.truncn (L (s/a)/L 2).
exists i; split; last exact lo.
rewrite ler_pdivlMr // in lo.
rewrite ltr_pdivrMr // in hi.
apply/andP; split.
- rewrite -ler_pdivlMr // -(real_exponential_logarithm laws pos)
    -[2](real_exponential_logarithm laws two)
    -real_exponential_natural_multiple real_exponential_order.
  exact lo.
- rewrite -ltr_pdivrMr // -(real_exponential_logarithm laws pos)
    -[2](real_exponential_logarithm laws two)
    -real_exponential_natural_multiple (real_exponential_strict_order laws).
  exact hi.
Qed.

(** Source for [aer_contact_dyadic_exists]: blueprint eq:ct:stopping-q.
    Take every dyadic multiple of a up to and including
    the last such multiple at most rho. *)
Theorem aer_contact_dyadic_exists : a <= rho ->
    exists k (t : 'I_k -> R), aer_contact_dyadic t.
Proof.
move=> ar; have [n [/andP[lo hi] bound]] := @radius rho ar.
pose t (i : 'I_n.+1) := 2^+(n-i)*a.
exists n.+1,t; constructor.
- move=> i; apply/andP; split.
  + rewrite /t -[leLHS]mul1r (ler_pM2r ap).
    exact (exprn_ege1 _ (ltW large)).
  + apply: (le_trans _ lo); by rewrite /t (ler_pM2r ap)
      (ler_eXn2l large) leq_subr.
- move=> i j ji; rewrite /t (ltr_pM2r ap) (ltr_eXn2l large).
  have le : (i <= n)%N := ltn_ord i.
  exact (ltn_sub2l (leq_trans ji le) ji).
- move=> [i iss]; rewrite /t /=; case: i iss=> [|i] iss room.
  + by rewrite subn0 mulrA -exprS leNgt hi in room.
  + have lt : (i < n)%N := iss.
    exists (@Ordinal n.+1 i (ltn_trans lt (ltnSn _))).
    by rewrite /t /= mulrA -exprS (subnSK lt).
- move=> s /andP[as' sr].
  have [j [/andP[js sj] _]] := @radius s as'.
  have le : (j <= n)%N.
    have h := le_lt_trans (le_trans js sr) hi.
    by rewrite (ltr_pM2r ap) (ltr_eXn2l large) ltnS in h.
  have lt : (n-j < n.+1)%N by rewrite ltnS leq_subr.
  exists (@Ordinal n.+1 _ lt).
  by rewrite /t /= (subKn le) js /= mulrA -exprS.
- by rewrite -[n.+1%:R]natr1 [1+_]addrC lerD2r.
Qed.
End Dyadic.
