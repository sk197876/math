(** OpenAI (2026), Lemma 7.1. Multiplication by a smooth factor at any order *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAlgebra.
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
Local Notation prod := (fun x y : C => x*y).

(** Source for [aer_fit_sum_left]: blueprint eq:ce:inverse.
    Pull a complex scalar through a convergent family. *)
Lemma aer_fit_sum_left (I : choiceType) (f : I -> C) x (z : C) :
  sum f x -> sum (fun i => z*f i) (z*x).
Proof.
apply: (@aer_fit_sum_map R I CR N gn CR N (fun y => z*y) (N z) f x
  (complex_modulus_ge0 z) (mulr0 _) (mulrDr _)).
by move=> y; rewrite complex_modulus_mul.
Qed.

(** Source for [aer_fit_sum_right]: blueprint eq:ce:inverse.
    A right scalar factor also commutes with the sum. *)
Lemma aer_fit_sum_right (I : choiceType) (f : I -> C) x (z : C) :
  sum f x -> sum (fun i => f i*z) (x*z).
Proof.
move=> full.
have same : (fun i => f i*z) = (fun i => z*f i)
  by apply: funext=> i; rewrite mulrC.
by rewrite same mulrC; exact (aer_fit_sum_left z full).
Qed.

(** Source for [aer_fit_multiply]: blueprint eq:ce:inverse.
    The two factors may have different orders. *)
Definition aer_fit_multiply (a b : coeff) :=
  @aer_fit_convolution R _ CR CR CR N gn prod a b.
Local Notation mul := aer_fit_multiply.

(** Source for [aer_fit_multiply_bound]: blueprint eq:ce:inverse.
    The smooth coefficient must have at least the absolute
    order of the distribution. *)
Theorem aer_fit_multiply_bound t a b A B :
  W `|t| a A -> W t b B -> W t (mul a b) (A*B).
Proof.
move=> ac bc.
apply: (@aer_fit_convolution_bound R _ CR CR CR N N N gn gn gn complete
  prod a b (w `|t|) (w t) (w t) A B (wp _) (wp _) (wp _)
  (@aer_fit_weight_product R m t) _ ac bc).
by move=> x y; rewrite complex_modulus_mul.
Qed.

(** Source for [aer_fit_multiply_sum]: blueprint eq:ce:inverse.
    Each coefficient is the sum of its convolution series. *)
Lemma aer_fit_multiply_sum t a b A B k :
  W `|t| a A -> W t b B ->
  sum (fun i => a i*b (k-i)) (mul a b k).
Proof.
move=> ac bc.
apply: (@aer_fit_convolution_converges R _ CR CR CR N N N gn gn gn complete
  prod a b (w `|t|) (w t) (w t) A B (wp _) (wp _) (wp _)
  (@aer_fit_weight_product R m t) _ ac bc k).
by move=> x y; rewrite complex_modulus_mul.
Qed.

(** Source for [aer_fit_multiply_smooth]: blueprint eq:ce:inverse.
    The class of every nonnegative order is an algebra. *)
Lemma aer_fit_multiply_smooth t a b A B :
  0 <= t -> W t a A -> W t b B -> W t (mul a b) (A*B).
Proof.
move=> tp ac bc; apply: (@aer_fit_multiply_bound t a b A B _ bc).
by rewrite ger0_norm.
Qed.

(** Source for [aer_fit_multiply_add]: blueprint eq:ce:inverse.
    Multiplication is additive in the distribution. *)
Lemma aer_fit_multiply_add t a b c A B D :
  W `|t| a A -> W t b B -> W t c D ->
  mul a (fun k => b k+c k) = (fun k => mul a b k+mul a c k).
Proof.
move=> ac bc cc; apply: funext=> k.
have one := aer_fit_multiply_sum k ac bc.
have two := aer_fit_multiply_sum k ac cc.
have both := aer_fit_multiply_sum k ac (aer_fit_wiener_add bc cc).
have same : (fun i => a i*(b (k-i)+c (k-i))) =
    (fun i => a i*b (k-i)+a i*c (k-i)) by apply: funext=> i; rewrite mulrDr.
rewrite same in both.
exact (aer_fit_sum_unique gn both (aer_fit_sum_add gn one two)).
Qed.

(** Source for [aer_fit_multiply_scale]: blueprint eq:ce:inverse.
    A constant factor can be taken out of the product. *)
Lemma aer_fit_multiply_scale t a b A B (z : C) :
  W `|t| a A -> W t b B ->
  mul a (fun k => z*b k) = (fun k => z*mul a b k).
Proof.
move=> ac bc; apply: funext=> k.
have one := aer_fit_sum_left z (aer_fit_multiply_sum k ac bc).
have two := aer_fit_multiply_sum k ac (aer_fit_wiener_scale z bc).
have same : (fun i => a i*(z*b (k-i))) =
    (fun i => z*(a i*b (k-i))) by apply: funext=> i; rewrite mulrCA.
rewrite same in two.
exact (aer_fit_sum_unique gn two one).
Qed.
End FitAlgebra.
