(** OpenAI (2026), Lemma 7.1. Addition and bounded linear maps *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitSumUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSumLinearity.
Variables (R : realType) (I : choiceType) (X : lmodType R).
Variable N : X -> R.
Hypothesis gn : is_real_norm N.


(** Source for [aer_fit_sum_add]: blueprint eq:ce:inverse.
    Take a common finite subset for the two approximations. *)
Lemma aer_fit_sum_add (f g : I -> X) (x y : X) :
  aer_fit_sum N f x -> aer_fit_sum N g y ->
  aer_fit_sum N (fun i => f i+g i) (x+y).
Proof.
move=> sf sg e ep.
have half : 0 < e/2 by lra.
have [A lo] := sf _ half.
have [B hi] := sg _ half.
exists (A `|` B)=> D sub.
have h1 := lo _ (fsubset_trans (fsubsetUl A B) sub).
have h2 := hi _ (fsubset_trans (fsubsetUr A B) sub).
rewrite big_split /= opprD addrACA.
apply: le_lt_trans (real_seminorm_triangle gn.1 _ _) _.
by rewrite [e]splitr; exact (ltrD h1 h2).
Qed.

(** Source for [aer_fit_sum_map]: blueprint eq:ce:inverse.
    An additive map with a homogeneous norm bound commutes
    with the limit of finite sums. *)
Lemma aer_fit_sum_map (Y : lmodType R) (M : Y -> R)
    (F : X -> Y) L (f : I -> X) (x : X) :
  0 <= L -> F 0 = 0 ->
  (forall z w, F (z+w) = F z+F w) ->
  (forall z, M (F z) <= L*N z) ->
  aer_fit_sum N f x ->
  aer_fit_sum M (fun i => F (f i)) (F x).
Proof.
move=> lp zero add bound sf e ep.
have step : 0 < L+1 by lra.
have [A tail] := sf _ (divr_gt0 ep step).
exists A=> B sub.
have comm : (\sum_(i <- B) F (f i)) = F (\sum_(i <- B) f i).
  elim/big_ind2: _=> [|a b c d -> ->|i _] //.
pose u := \sum_(i <- B) f i.
have lin : F (u-x) = F u-F x by apply: (addIr (F x)); rewrite -add !subrK.
rewrite comm -lin.
have small : N (u-x) < e/(L+1) := tail B sub.
rewrite ltr_pdivlMr // in small.
apply: le_lt_trans (bound _) _.
have nz := real_seminorm_nonnegative gn.1 (u-x).
by rewrite mulrDr mulr1 [N _*L]mulrC in small; lra.
Qed.

(** Source for [aer_fit_sum_negate]: blueprint eq:ce:inverse.
    Negation preserves convergence. *)
Lemma aer_fit_sum_negate (f : I -> X) (x : X) :
  aer_fit_sum N f x -> aer_fit_sum N (fun i => -f i) (-x).
Proof.
move=> sf e ep.
have [A tail] := sf _ ep.
exists A=> B sub.
by rewrite sumrN opprK addrC (real_seminorm_subtract gn.1); exact (tail B sub).
Qed.

(** Source for [aer_fit_sum_subtract]: blueprint eq:ce:inverse.
    Subtract the coefficients term by term. *)
Lemma aer_fit_sum_subtract (f g : I -> X) (x y : X) :
  aer_fit_sum N f x -> aer_fit_sum N g y ->
  aer_fit_sum N (fun i => f i-g i) (x-y).
Proof.
move=> sf sg; exact (aer_fit_sum_add sf (aer_fit_sum_negate sg)).
Qed.

(** Source for [aer_fit_sum_finite_exchange]: blueprint eq:ce:inverse.
    A finite sum of families has the sum of the limits as
    its limit. *)
Lemma aer_fit_sum_finite_exchange (J : choiceType) (A : {fset J})
    (f : J -> I -> X) (x : J -> X) :
  (forall j, j \in A -> aer_fit_sum N (f j) (x j)) ->
  aer_fit_sum N (fun i => \sum_(j <- A) f j i) (\sum_(j <- A) x j).
Proof.
move=> hx; elim/fset1U_rect: A hx=> [|j A out ih] hx.
- rewrite big_seq_fset0; move=> e ep; exists fset0=> B _.
  have eqn : (\sum_(i <- B) \sum_(k <- fset0) f k i) = 0.
    by apply: big1=> i _; rewrite big_seq_fset0.
  by rewrite eqn subrr (real_seminorm_zero gn.1).
have eqn : (fun i => \sum_(k <- j |` A) f k i) =
    (fun i => f j i+ \sum_(k <- A) f k i).
  by apply: funext=> i; rewrite big_fsetU1.
rewrite eqn big_fsetU1 //.
apply: aer_fit_sum_add.
- exact (hx j (fset1U1 _ _)).
apply: ih=> k ak; exact (hx k (fsubsetP (fsubsetU1 j A) k ak)).
Qed.
End FitSumLinearity.
