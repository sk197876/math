(** OpenAI (2026), Lemma 7.1. Products of scalar cutoff coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitTensor.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation v n := (1+ `|n%:~R:R|).
Local Notation one d n := ((v n)^+d).

(** Source for [aer_fit_tensor_frequency]: blueprint eq:ce:inverse.
    The product of the one-dimensional weights dominates the
    frequency weight on the lattice. *)
Lemma aer_fit_tensor_frequency (k : L) : F k <= \prod_(i<m) v (k i).
Proof.
rewrite /F.
suff whole (s : seq 'I_m) :
    1+(\sum_(i <- s) `|nu k i|) <= \prod_(i <- s) v (k i) by exact: whole.
elim: s=> [|i s ih]; first by rewrite !big_nil addr0.
rewrite !big_cons.
have pos : 0 <= v (k i) by rewrite addr_ge0 ?ler01 ?normr_ge0.
apply: le_trans _ (ler_wpM2l pos ih).
have low : 0 <= \sum_(j <- s) `|nu k j|
  by apply: sumr_ge0=> j _; exact: normr_ge0.
have term := mulr_ge0 (normr_ge0 (nu k i)) low.
by rewrite mulrDl !mulrDr !mulr1 !mul1r; lra.
Qed.

(** Source for [aer_fit_tensor_weight]: blueprint eq:ce:inverse.
    Raise the frequency bound to the required nonnegative power. *)
Lemma aer_fit_tensor_weight (d : nat) k :
  w d%:Z k <= \prod_(i<m) one d (k i).
Proof.
have pos := ltW (@aer_fit_frequency_positive R m k).
have le := aer_fit_tensor_frequency k.
have pow := lerXn2r d pos (le_trans pos le) le.
have same : (\prod_(i<m) v (k i))^+d = \prod_(i<m) one d (k i).
  elim/big_ind2: _=> [|a b c h ab ch|i _] //.
  - by rewrite expr1n.
  by rewrite exprMn ab ch.
by rewrite same in pow.
Qed.

(** Source for [aer_fit_tensor]: blueprint eq:ce:inverse.
    Form the coefficients of a product of functions of one variable. *)
Definition aer_fit_tensor (a : 'I_m -> int -> C) (k : L) :=
  \prod_(i<m) a i (k i).

(** Source for [aer_fit_tensor_bound]: blueprint eq:ce:inverse.
    Enlarge a finite set to a grid, factor the sum, and apply
    the one-dimensional estimate in each coordinate. *)
Theorem aer_fit_tensor_bound (a : 'I_m -> int -> C) d M :
  (forall i, W1 d (a i) M) ->
  W d%:Z (aer_fit_tensor a) (M^+m).
Proof.
move=> bd D.
have [A hit] := aer_fit_grid_cover D.
have inside := hit A (fsubset_refl _).
pose t := fun k : L => w d%:Z k*N (aer_fit_tensor a k).
have nt k : 0 <= t k by rewrite /t mulr_ge0 ?complex_modulus_ge0 ?ltW ?wp.
apply: le_trans (aer_fit_grid_dominance nt inside) _.
pose u (i : 'I_m) (n : int) := one d n*N (a i n).
have dom k : t k <= \prod_(i<m) u i (k i).
  have same : N (aer_fit_tensor a k) = \prod_(i<m) N (a i (k i)).
    rewrite /aer_fit_tensor; elim/big_ind2: _=> [|b c e l bc el|i _] //.
    - by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
    by rewrite complex_modulus_mul bc el.
  rewrite /u big_split /= /t -same.
  exact (ler_wpM2r (complex_modulus_ge0 _) (aer_fit_tensor_weight d _)).
have le : (\sum_(k <- G A) t k) <= \sum_(k <- G A) \prod_(i<m) u i (k i).
  by apply: ler_sum=> k _; exact: dom.
apply: le_trans le _; rewrite (aer_fit_grid_factor u A).
have eqn : M^+m = \prod_(i<m) M by rewrite prodr_const card_ord.
rewrite eqn; apply: ler_prod=> i _; apply/andP; split; last exact (bd i A).
apply: sumr_ge0=> n _.
by rewrite /u mulr_ge0 ?complex_modulus_ge0 ?exprn_ge0 ?addr_ge0 ?ler01 ?normr_ge0.
Qed.
End FitTensor.
