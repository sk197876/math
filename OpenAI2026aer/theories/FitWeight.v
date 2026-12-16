(** OpenAI (2026), Lemma 7.1. Polynomial weights on the frequency lattice *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitWeight.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).


(** Source for [aer_fit_frequency]: blueprint eq:ce:inverse.
    The weight at order one is one plus the sum of the
    absolute frequencies. *)
Definition aer_fit_frequency (k : L) :=
  1 + \sum_(i < m) `|nu k i|.
Local Notation F := aer_fit_frequency.

(** Source for [aer_fit_weight]: blueprint eq:ce:inverse.
    Use signed integral orders for the positive and negative
    regularity estimates. *)
Definition aer_fit_weight (t : int) (k : L) := (F k) ^ t.
Local Notation w := aer_fit_weight.

(** Source for [aer_fit_frequency_one]: blueprint eq:ce:inverse.
    The constant term keeps the weight away from zero. *)
Lemma aer_fit_frequency_one k : 1 <= F k.
Proof.
by rewrite /F lerDl; apply: sumr_ge0=> i _; exact: normr_ge0.
Qed.

(** Source for [aer_fit_frequency_positive]: blueprint eq:ce:inverse.
    Division by the weight is defined at every frequency. *)
Lemma aer_fit_frequency_positive k : 0 < F k.
Proof. exact (lt_le_trans ltr01 (aer_fit_frequency_one k)). Qed.

(** Source for [aer_fit_frequency_even]: blueprint eq:ce:inverse.
    Changing the sign of a frequency preserves its size. *)
Lemma aer_fit_frequency_even k : F (-k) = F k.
Proof.
rewrite /F; congr (1 + _); apply: eq_bigr=> i _.
by rewrite ffunE intrN normrN.
Qed.

(** Source for [aer_fit_frequency_coordinate]: blueprint
    eq:ce:inverse. Each individual frequency costs one derivative. *)
Lemma aer_fit_frequency_coordinate (k : L) i : `|nu k i| <= F k.
Proof.
rewrite /F (bigD1 i) //=.
apply: (ler_wpDl ler01).
by rewrite lerDl; apply: sumr_ge0=> j _; exact: normr_ge0.
Qed.

(** Source for [aer_fit_frequency_product]: blueprint eq:ce:inverse.
    The triangle inequality gives submultiplicativity. *)
Lemma aer_fit_frequency_product k h : F (k+h) <= F k*F h.
Proof.
pose u (k : L) := \sum_(i < m) `|nu k i|.
have pos p : 0 <= u p by apply: sumr_ge0=> i _; exact: normr_ge0.
have sum : u (k+h) <= u k+u h.
  rewrite /u -big_split /=; apply: ler_sum=> i _.
  by rewrite ffunE intrD; exact: ler_normD.
change (is_true (1+u (k+h) <= (1+u k)*(1+u h))).
apply: le_trans (lerD (le_refl 1) sum) _.
have more := mulr_ge0 (pos k) (pos h).
by rewrite mulrDl !mulrDr !mulr1 !mul1r; lra.
Qed.

(** Source for [aer_fit_weight_positive]: blueprint eq:ce:inverse.
    Weights of negative order are also positive. *)
Lemma aer_fit_weight_positive t k : 0 < w t k.
Proof. exact (exprz_gt0 t (aer_fit_frequency_positive k)). Qed.

(** Source for [aer_fit_weight_order]: blueprint eq:ce:inverse.
    A higher derivative order gives a larger weight. *)
Lemma aer_fit_weight_order t u k : t <= u -> w t k <= w u k.
Proof. by move=> le; exact (ler_weXz2l (aer_fit_frequency_one k) le). Qed.

(** Source for [aer_fit_weight_add]: blueprint eq:ce:inverse.
    Multiplication adds regularity orders at one frequency. *)
Lemma aer_fit_weight_add t u k : w (t+u) k = w t k*w u k.
Proof. by rewrite /w expfzDr ?lt0r_neq0 ?aer_fit_frequency_positive. Qed.

(** Source for [aer_fit_weight_product]: blueprint eq:ce:inverse.
    To estimate the product at a negative order, charge the
    absolute value of the order to the smooth factor. *)
Lemma aer_fit_weight_product t i j :
  w t (i+j) <= w `|t| i*w t j.
Proof.
rewrite /w.
case: (lerP 0 t)=> sign.
- rewrite ger0_norm // -expfzMl.
  exact (ler_wpXz2r sign (ltW (aer_fit_frequency_positive (i+j)))
    (mulr_ge0 (ltW (aer_fit_frequency_positive i))
      (ltW (aer_fit_frequency_positive j))) (aer_fit_frequency_product i j)).
rewrite (ler0_norm (ltW sign)) -invr_expz [(_ ^ t)^-1*_]mulrC.
have pos := aer_fit_weight_positive t i.
rewrite ler_pdivlMr // -expfzMl.
have rev := aer_fit_frequency_product (i+j) (-i).
rewrite aer_fit_frequency_even addrAC addrN add0r in rev.
exact (ler_wnXz2r (ltW sign)
  (mulr_gt0 (aer_fit_frequency_positive (i+j)) (aer_fit_frequency_positive i))
  (aer_fit_frequency_positive j) rev).
Qed.
End FitWeight.
