(** OpenAI (2026), Lemma 7.1. The multiplier of the Laplacian *)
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

Section FitSymbol.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).


(** Source for [aer_fit_symbol]: blueprint eq:ce:inverse.
    The symbol of minus the Laplacian is the sum of the
    squares of the frequencies. *)
Definition aer_fit_symbol (k : L) := \sum_(i<m) (nu k i)^+2.
Local Notation E := aer_fit_symbol.

(** Source for [aer_fit_symbol_coordinate]: blueprint eq:ce:inverse.
    Each square is bounded by the symbol. *)
Lemma aer_fit_symbol_coordinate (k : L) i : (nu k i)^+2 <= E k.
Proof.
rewrite /E (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _; exact: sqr_ge0.
Qed.

(** Source for [aer_fit_symbol_gap]: blueprint eq:ce:inverse.
    A nonzero lattice vector has a coordinate of absolute value
    at least one. *)
Lemma aer_fit_symbol_gap k : k != 0 -> 1 <= E k.
Proof.
move=> nz.
have [i hit] : exists i, k i != 0.
  apply: contrapT=> out.
  apply: (negP nz); apply/eqP; apply/ffunP=> i.
  rewrite ffunE; case: (eqVneq (k i) 0)=> // hit.
  by exfalso; apply: out; exists i.
have low : 1 <= `|nu k i| by rewrite -intr_norm -natr_absz ler1n absz_gt0.
have sq := lerXn2r 2 ler01 (normr_ge0 _) low.
rewrite expr1n -normrX (ger0_norm (sqr_ge0 _)) in sq.
exact (le_trans sq (aer_fit_symbol_coordinate _ _)).
Qed.

(** Source for [aer_fit_symbol_even]: blueprint eq:ce:inverse.
    The inverse respects conjugate symmetry. *)
Lemma aer_fit_symbol_even k : E (-k) = E k.
Proof.
by apply: eq_bigr=> i _; rewrite ffunE intrN sqrrN.
Qed.

(** Source for [aer_fit_symbol_weight]: blueprint eq:ce:inverse.
    The square of the frequency weight is at most the symbol
    times the square of one plus the dimension. *)
Lemma aer_fit_symbol_weight k :
  k != 0 -> (F k)^+2 <= (1+m%:R)^+2*E k.
Proof.
move=> nz; have low := aer_fit_symbol_gap nz.
have pos := le_trans ler01 low.
pose r := Num.sqrt (E k).
have ge : 1 <= r.
  by rewrite -(ler_sqr ler01 (sqrtr_ge0 _)) /r sqr_sqrtr // expr1n.
have each i : `|nu k i| <= r.
  by rewrite -(ler_sqr (normr_ge0 _) (sqrtr_ge0 _)) /r sqr_sqrtr // -normrX (ger0_norm (sqr_ge0 _));
    exact (aer_fit_symbol_coordinate k i).
have top : F k <= (1+m%:R)*r.
  rewrite /aer_fit_frequency mulrDl mul1r mulr_natl.
  apply: lerD ge _.
  have same : r*+m = \sum_(i<m) r by rewrite sumr_const card_ord.
  by rewrite same; apply: ler_sum=> i _; exact (each i).
have bound := lerXn2r 2 (ltW (@aer_fit_frequency_positive R m k))
  (le_trans (ltW (@aer_fit_frequency_positive R m k)) top) top.
by rewrite exprMn /r sqr_sqrtr in bound.
Qed.

(** Source for [aer_fit_symbol_gain]: blueprint eq:ce:inverse.
    Division by the symbol gains two orders at every nonzero
    frequency, also for negative starting orders. *)
Theorem aer_fit_symbol_gain t k :
  k != 0 -> w (t+2) k/E k <= (1+m%:R)^+2*w t k.
Proof.
move=> nz; have pos := lt_le_trans ltr01 (aer_fit_symbol_gap nz).
rewrite ler_pdivrMr // aer_fit_weight_add [(_ * _)*E k]mulrAC
  [w t k*_]mulrC.
exact (ler_wpM2r (ltW (@aer_fit_weight_positive R m t k))
  (aer_fit_symbol_weight nz)).
Qed.
End FitSymbol.
