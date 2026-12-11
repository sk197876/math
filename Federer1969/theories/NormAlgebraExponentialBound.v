(** Federer (1969), 5.4.11, p. 633. The operator exponential is
    bounded by the scalar exponential of the operator norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology sequences exp.
From Federer Require Import AlgebraUP DividedBinomial RealNormUP NormMetric
  NormSequenceClosedBound.
From Federer Require Import NormAlgebraExponentialSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [norm_algebra_exponential_bound]:
    5.4.11, p. 633. The operator-norm bound in the opening paragraph.
    Direct formalisation by comparison with the scalar exponential series
    when the unit has norm at most one. *)
Theorem norm_algebra_exponential_bound (R : realType) (A : algebra R)
    (N : A -> R) (hN : is_real_norm N) (E : A -> A) :
  (forall x y, N (alg_mul A x y) <= N x * N y) -> N (alg_one A) <= 1 ->
  (forall s, 0 <= s -> forall e, 0 < e -> exists j : nat,
    forall n, (j <= n)%N -> forall x, N x <= s ->
      N (norm_algebra_exponential_partial x n - E x) < e) ->
  forall x, N (E x) <= expR (N x).
Proof.
move=> hM h1 hUniform x.
have hx := real_seminorm_nonnegative hN.1 x.
have hnon n : (0:R) <= exp_coeff (N x) n.
  by rewrite /exp_coeff /= divr_ge0 ?exprn_ge0 ?ler0n.
have hMono : nondecreasing_seq (series (exp_coeff (N x))).
  apply: nondecreasing_series=> n _ _; exact (hnon n).
have hScalar n : series (exp_coeff (N x)) n <= expR (N x).
  exact (nondecreasing_cvgn_le hMono (is_cvg_series_exp_coeff (N x)) n).
apply: (@norm_sequence_limit_closed_bound R A N hN.1
  (norm_algebra_exponential_partial x) (E x) (expR (N x)) 0%N).
- move=> e he.
  have [j hj] := hUniform (N x) hx e he.
  by exists j=> n hn; exact (hj n hn x (lexx _)).
move=> n _.
apply: le_trans (real_seminorm_sum hN.1 _) _.
apply: le_trans (_ : \sum_(i < n) N (divided_power x i) <= \sum_(i < n) exp_coeff (N x) i) _.
- apply: ler_sum=> i _.
  apply: le_trans (@norm_algebra_divided_power_bound R A N hN hM x (N x) i hx (lexx _)) _.
  have hb := ler_wpM2l (hnon i) h1.
  by move: hb; rewrite mulr1.
by move: (hScalar n); rewrite seriesEord.
Qed.
