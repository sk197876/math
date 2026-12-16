(** OpenAI (2026), Lemma 6.3. The first and last levels of each band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy GridPrice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridLevels.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).
Variables (F : R) (B : nat -> R) (q : nat).

(** Source for [aer_grid_level_order]: blueprint
    ex:new-band-spacing. Use the order of the starting
    levels also at the last band. *)
Lemma aer_grid_level_order :
    (forall i, (i <= q)%N ->
      0 < B i /\ ((i < q)%N -> 2* B i < B i.+1)) ->
    forall i j, (i <= j)%N -> (j <= q)%N -> B i <= B j.
Proof.
move=> levels i j; elim: j=> [|j ih] ij jq.
  by move: ij; rewrite leqn0=> /eqP ->.
move: ij; rewrite leq_eqVlt=> /orP[/eqP ->|step]; first exact: lexx.
have sub := leq_trans (leqnSn j) jq.
have [pos next] := levels _ sub.
apply: le_trans (ih step sub) _.
by have := next jq; lra.
Qed.

(** Source for [aer_grid_levels]: blueprint eq:pk:all-contact-bound.
    Use the first level to compare all the eighth roots
    with F. In particular a bounded error in the starting
    level still leaves half the band free. *)
Theorem aer_grid_levels (T A : R) :
    2 <= F -> A <= F^+2 ->
    2* F^+2 < B 0%N -> 2* F^+3 <= pow (B 0%N) (1/10) ->
    2* B q < T/2 ->
    (forall i, (i <= q)%N ->
      0 < B i /\ ((i < q)%N -> 2* B i < B i.+1)) ->
    forall i, (i <= q)%N ->
      [ /\ 1 < B i, 2* F^+3 <= pow (B i) (1/8),
           F^+2+A <= B i/2 & 2* B i < T/2 ].
Proof.
move=> f2 small bottom rate last levels i iq.
have one : 1 <= F by lra.
have sq := ler_peMl (le_trans ler01 one) one.
rewrite -expr2 in sq.
have start : 1 < B 0%N by lra.
have low := aer_grid_level_order levels (leq0n i) iq.
have high := aer_grid_level_order levels iq (leqnn q).
have size := lt_le_trans start low.
have tenth := le_trans rate (aer_grid_first_level start low).
have root : pow (B i) (1/8) <= B i.
  have bp := lt_trans ltr01 size.
  have hp : 0 < log0 (B i).
    by rewrite -(real_exponential_strict_order laws)
      (real_exponential_zero laws) (real_exponential_logarithm laws bp).
  rewrite (real_power_positive_base _ bp)
    -[leRHS](real_exponential_logarithm laws bp) real_exponential_order.
  by lra.
have cube : 2* F^+2 <= F^+3.
  by rewrite exprS; exact (ler_wpM2r (sqr_ge0 F) f2).
have full := le_trans tenth root.
by split=> //; lra.
Qed.
End GridLevels.
