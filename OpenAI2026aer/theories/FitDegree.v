(** OpenAI (2026), Lemma 7.1. Counting the modes of a fixed degree *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDegree.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).


(** Source for [aer_fit_degree]: blueprint eq:ce:inverse.
    Use the sum of absolute integer coordinates to divide the
    frequency lattice into finite sets. *)
Definition aer_fit_degree (k : L) := (\sum_(i<m) `|k i|)%N.
Local Notation deg := aer_fit_degree.

(** Source for [aer_fit_frequency_degree]: blueprint
    eq:ce:inverse. Convert from the integer degree to the
    frequency weight. *)
Lemma aer_fit_frequency_degree k : F k = 1+(deg k)%:R.
Proof.
rewrite /aer_fit_frequency /deg natr_sum; congr (1 + _).
by apply: eq_bigr=> i _; rewrite natr_absz intr_norm.
Qed.

(** Source for [aer_fit_degree_coordinate]: blueprint
    eq:ce:inverse. Each absolute coordinate is at most the
    degree. *)
Lemma aer_fit_degree_coordinate (k : L) i : (`|k i| <= deg k)%N.
Proof.
by rewrite /deg (bigD1 i) //= leq_addr.
Qed.

(** Source for [aer_fit_degree_integer]: blueprint eq:ce:inverse.
    The sign and absolute value determine an integer. *)
Lemma aer_fit_degree_integer (x y : int) :
  (x < 0) = (y < 0) -> `|x|%N = `|y|%N -> x = y.
Proof.
case: x=> [a|a]; case: y=> [b|b] //= _.
- by move=> ->.
by move=> [->].
Qed.

(** Source for [aer_fit_degree_count]: blueprint eq:ce:inverse.
    Inject each finite set of modes of degree at most s into
    the box of signs and absolute coordinates. *)
Theorem aer_fit_degree_count (A : {fset L}) s :
  (forall k, k \in A -> (deg k <= s)%N) ->
  (#|` A| <= (2*s.+1)^m)%N.
Proof.
move=> bd.
have bound (k : A) i : (`|val k i| < s.+1)%N.
  exact (leq_trans (aer_fit_degree_coordinate _ _) (bd _ (valP k))).
pose code (k : A) : {ffun 'I_m -> bool * 'I_s.+1} := [ffun i => (val k i < 0, Ordinal (bound k i))].
have inj : injective code.
  move=> x y eqn; apply: val_inj; apply/ffunP=> i.
  have e := congr1 (fun t : {ffun 'I_m -> bool * 'I_s.+1} => t i) eqn.
  rewrite /code !ffunE in e.
  apply: aer_fit_degree_integer; first exact (congr1 fst e).
  exact (congr1 (fun p => val p.2) e).
have size := leq_card code inj.
by rewrite card_ffun card_prod card_bool !card_ord -cardfE in size.
Qed.

(** Source for [aer_fit_degree_price]: blueprint eq:ce:inverse.
    Charging m plus two orders makes the total weight of each
    degree bounded by a constant times a reciprocal square. *)
Lemma aer_fit_degree_price (A : {fset L}) s :
  (forall k, k \in A -> deg k = s) ->
  (\sum_(k <- A) w (- (m+2)%:Z) k) <= 2^+m/(1+s%:R)^+2.
Proof.
move=> ds.
have size : (#|` A| <= (2*s.+1)^m)%N.
  apply: aer_fit_degree_count=> k hk; by rewrite (ds k hk).
pose u : R := 1+s%:R.
have pos : 0 < u by rewrite /u ltr_wpDr ?ltr01 ?ler0n.
have low : (#|` A|)%:R <= (2*u)^+m.
  have same : (2*u)^+m = ((2*s.+1)^m)%:R.
    by rewrite natrX natrM /u -[s.+1]add1n natrD.
  by rewrite same ler_nat.
have same k (hk : k \in A) : w (- (m+2)%:Z) k = (u^+(m+2))^-1.
  by rewrite /aer_fit_weight aer_fit_frequency_degree (ds k hk) -invr_expz.
have fixed : (\sum_(k <- A) w (- (m+2)%:Z) k) =
    (#|` A|)%:R/(u^+(m+2)).
  transitivity (\sum_(k <- A) (u^+(m+2))^-1).
  - by apply: eq_fbigr=> k hk _; exact (same k hk).
  by rewrite big_seq_fsetE sumr_const -cardfE mulr_natl.
rewrite fixed ler_pdivrMr ?exprn_gt0 //.
have ne := lt0r_neq0 (exprn_gt0 2 pos).
rewrite exprD mulrACA.
change (is_true ((#|` A|)%:R <= (2^+m*u^+m)*((u^+2)^-1*u^+2))).
by rewrite (mulVf ne) mulr1 -exprMn.
Qed.
End FitDegree.
