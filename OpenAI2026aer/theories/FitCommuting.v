(** OpenAI (2026), Lemma 7.1. Action of several smooth factors on distributions *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitAlgebraLaws FitAssociative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitCommuting.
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


(** Source for [aer_fit_zero_multiply]: blueprint eq:ce:inverse.
    A vanishing coefficient annihilates the distribution. *)
Lemma aer_fit_zero_multiply t a A :
  W t a A -> mul (fun _ => 0) a = (fun _ => 0).
Proof.
move=> ac; apply: funext=> k.
have bd := aer_fit_multiply_bound (@aer_fit_wiener_zero R m `|t|) ac.
have le := aer_fit_wiener_coefficient k bd.
rewrite mul0r mul0r in le.
by apply/eqP; rewrite -complex_modulus_eq0 eq_le le complex_modulus_ge0.
Qed.

(** Source for [aer_fit_multiply_interchange]: blueprint
    eq:ce:inverse. Two smooth factors commute as operators on
    distributions of either sign of regularity. *)
Theorem aer_fit_multiply_interchange t a b u A B M :
  W `|t| a A -> W `|t| b B -> W t u M ->
  mul a (mul b u) = mul b (mul a u).
Proof.
move=> ac bc uc; apply: funext=> k.
by rewrite (aer_fit_multiply_associative ac bc uc)
  (aer_fit_multiply_associative bc ac uc)
  (aer_fit_multiply_commute (normr_ge0 _) ac bc).
Qed.

(** Source for [aer_fit_multiply_sequence]: blueprint eq:ce:inverse.
    Commute a smooth factor with a finite sum. *)
Lemma aer_fit_multiply_sequence (I : Type) (s : seq I) (b : I -> coeff)
    (D : I -> R) t a A :
  W `|t| a A -> (forall i, W t (b i) (D i)) ->
  W t (fun k => \sum_(i <- s) b i k) (\sum_(i <- s) D i) /\
  mul a (fun k => \sum_(i <- s) b i k) =
    (fun k => \sum_(i <- s) mul a (b i) k).
Proof.
move=> ac bc.
elim: s=> [|i s [bd eqn]].
- have null (c : I -> coeff) :
      (fun k => \sum_(i <- [::]) c i k) = (fun _ => 0)
    by apply: funext=> k; rewrite big_nil.
  rewrite (null b) big_nil (@aer_fit_multiply_zero R m t _ _ ac).
  split; first exact (@aer_fit_wiener_zero R m t).
  by apply: funext=> k; rewrite big_nil.
have head (c : I -> coeff) :
    (fun k => \sum_(j <- i::s) c j k) =
      (fun k => c i k+\sum_(j <- s) c j k)
  by apply: funext=> k; rewrite big_cons.
rewrite (head b) big_cons; split; first exact (aer_fit_wiener_add (bc i) bd).
rewrite (aer_fit_multiply_add ac (bc i) bd) eqn.
by apply: funext=> k; rewrite big_cons.
Qed.

(** Source for [aer_fit_multiply_finite]: blueprint eq:ce:inverse.
    The finite family may be indexed by coordinate directions
    or by terms of the elliptic system. *)
Lemma aer_fit_multiply_finite (I : finType) (b : I -> coeff)
    (D : I -> R) t a A :
  W `|t| a A -> (forall i, W t (b i) (D i)) ->
  mul a (fun k => \sum_i b i k) = (fun k => \sum_i mul a (b i) k).
Proof.
move=> ac bc.
exact (@aer_fit_multiply_sequence I (index_enum I) b D t a A ac bc).2.
Qed.
End FitCommuting.
