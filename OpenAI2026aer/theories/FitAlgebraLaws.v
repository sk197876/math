(** OpenAI (2026), Lemma 7.1. Finite sums and the algebra of Fourier coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAlgebraLaws.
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

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).


(** Source for [aer_fit_wiener_sum]: blueprint eq:ce:inverse.
    Sum weighted bounds over a finite set of components. *)
Lemma aer_fit_wiener_sum (I : finType) t (a : I -> coeff) (A : I -> R) :
  (forall i, W t (a i) (A i)) ->
  W t (fun k => \sum_i a i k) (\sum_i A i).
Proof.
move=> ac B.
have cap : (\sum_i \sum_(k <- B) w t k*N (a i k)) <= \sum_i A i.
  by apply: ler_sum=> i _; exact (ac i B).
rewrite exchange_big in cap.
apply: le_trans _ cap; apply: ler_sum=> k _.
rewrite -mulr_sumr; apply: ler_wpM2l; first exact (ltW (wp _ _)).
elim/big_ind2: _=> [|x y b c xb yc|i _] //.
- by rewrite (real_seminorm_zero gn.1).
exact (le_trans (real_seminorm_triangle gn.1 _ _) (lerD xb yc)).
Qed.

(** Source for [aer_fit_wiener_uniform_sum]: blueprint
    eq:ce:inverse. A uniform component bound costs at most
    the cardinality of the index set. *)
Lemma aer_fit_wiener_uniform_sum (I : finType) t (a : I -> coeff) A :
  (forall i, W t (a i) A) ->
  W t (fun k => \sum_i a i k) (#|I|%:R*A).
Proof.
move=> ac; have all := @aer_fit_wiener_sum I t a (fun _ => A) ac.
by rewrite sumr_const -mulr_natl in all.
Qed.

(** Source for [aer_fit_multiply_zero]: blueprint eq:ce:inverse.
    Multiplication sends the zero distribution to zero. *)
Lemma aer_fit_multiply_zero (t : int) a A :
  W `|t| a A -> mul a (fun _ => 0) = (fun _ => 0).
Proof.
move=> ac; apply: funext=> k.
have bd := aer_fit_multiply_bound ac (@aer_fit_wiener_zero R m t).
have le := aer_fit_wiener_coefficient k bd.
rewrite mulr0 mul0r in le.
by apply/eqP; rewrite -complex_modulus_eq0 eq_le le complex_modulus_ge0.
Qed.

(** Source for [aer_fit_multiply_subtract]: blueprint
    eq:ce:inverse. At any order, multiplication by a fixed
    smooth coefficient respects differences. *)
Lemma aer_fit_multiply_subtract t a b c A B D :
  W `|t| a A -> W t b B -> W t c D ->
  mul a (fun k => b k-c k) = (fun k => mul a b k-mul a c k).
Proof.
move=> ac bc cc; apply: funext=> k.
have one := aer_fit_multiply_sum k ac bc.
have two := aer_fit_multiply_sum k ac cc.
have both := aer_fit_multiply_sum k ac (aer_fit_wiener_subtract bc cc).
have same : (fun i => a i*(b (k-i)-c (k-i))) =
    (fun i => a i*b (k-i)-a i*c (k-i)) by apply: funext=> i; rewrite mulrBr.
rewrite same in both.
exact (aer_fit_sum_unique gn both (aer_fit_sum_subtract gn one two)).
Qed.

(** Source for [aer_fit_multiply_commute]: blueprint
    eq:ce:inverse. Two factors of nonnegative order commute. *)
Lemma aer_fit_multiply_commute t a b A B :
  0 <= t -> W t a A -> W t b B -> mul a b = mul b a.
Proof.
move=> tp ac bc; apply: funext=> k.
have ac' : W `|t| a A by rewrite ger0_norm.
have bc' : W `|t| b B by rewrite ger0_norm.
pose h (i : L) := k-i.
have inv : cancel h h by move=> i; rewrite /h opprB addrCA subrr addr0.
have one := @aer_fit_sum_permutation R _ CR N _ h h _ _ inv inv
  (aer_fit_multiply_sum k ac' bc).
have two := aer_fit_multiply_sum k bc' ac.
have same : (fun j => a (h j)*b (k-h j)) = (fun j => b j*a (k-j)).
  by apply: funext=> j; change (a (h j)*b (h (h j)) = b j*a (h j)); rewrite inv mulrC.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.
End FitAlgebraLaws.
