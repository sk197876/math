(** OpenAI (2026), Lemma 7.1. A small perturbation of a diagonal Laplacian *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSecondOrder.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).

(** Source for [aer_fit_partial]: blueprint eq:ce:inverse.
    An absent index denotes the identity, so the same expression
    treats terms of differential order zero, one and two. *)
Definition aer_fit_partial (i : idx) (a : coeff) :=
  if i is Some j then d j a else a.
Local Notation D := aer_fit_partial.

(** Source for [aer_fit_partial_bound]: blueprint eq:ce:inverse.
    Either choice costs at most one order. *)
Lemma aer_fit_partial_bound t i a A :
  W (t+1) a A -> W t (D i a) A.
Proof.
move=> ac; case: i=> [i|] /=.
- exact (aer_fit_differentiation_bound i ac).
apply: (aer_fit_wiener_order _ (le_refl _) ac).
by rewrite lerDl ler01.
Qed.

(** Source for [aer_fit_partial_zero]: blueprint eq:ce:inverse.
    The zero input has zero output. *)
Lemma aer_fit_partial_zero i : D i zero = zero.
Proof. by case: i=> [i|] //; apply: funext=> k; rewrite /D /d /= mulr0. Qed.

(** Source for [aer_fit_partial_subtract]: blueprint eq:ce:inverse.
    These operators respect differences at every frequency. *)
Lemma aer_fit_partial_subtract i a b :
  D i (fun k => a k-b k) = (fun k => D i a k-D i b k).
Proof. by case: i=> [i|] //; apply: funext=> k; rewrite /D /d /= mulrBr. Qed.

(** Source for [aer_fit_partial_pair]: blueprint eq:ce:inverse.
    A term of the system has at most two partial derivatives. *)
Lemma aer_fit_partial_pair t i j a A :
  W (t+2) a A -> W t (D i (D j a)) A.
Proof.
move=> ac; apply: aer_fit_partial_bound; apply: aer_fit_partial_bound.
by rewrite -addrA.
Qed.

Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx)
  (c : J -> I -> coeff).
Local Notation row a j r := (D (p j r) (D (q j r) (a (source j r)))).

(** Source for [aer_fit_second_order]: blueprint eq:ce:inverse.
    The coefficients may couple the components. Each equation
    contains a fixed finite number of terms. *)
Definition aer_fit_second_order (a : field) (j : J) (k : L) :=
  \sum_r mul (c j r) (row a j r) k.
Local Notation G := aer_fit_second_order.

Variables (t : int) (eps : R).
Hypothesis small : forall j r, W `|t| (c j r) eps.

(** Source for [aer_fit_second_zero]: blueprint eq:ce:inverse.
    The linear perturbation preserves zero. *)
Lemma aer_fit_second_zero : G (fun _ => zero) = (fun _ => zero).
Proof.
apply: funext=> j; apply: funext=> k; apply: big1=> r _.
by rewrite !aer_fit_partial_zero (@aer_fit_multiply_zero R m t _ _ (small j r)).
Qed.

(** Source for [aer_fit_second_bound]: blueprint eq:ce:inverse.
    Estimate the perturbation on the full signed scale. *)
Theorem aer_fit_second_bound a A :
  S (t+2) a A -> S t (G a) (#|I|%:R*eps*A).
Proof.
move=> ac j; rewrite -mulrA.
apply: (@aer_fit_wiener_uniform_sum R m I t
  (fun r => mul (c j r) (row a j r)) (eps*A))=> r.
exact (aer_fit_multiply_bound (small j r) (aer_fit_partial_pair _ _ (ac _))).
Qed.

(** Source for [aer_fit_second_subtract]: blueprint eq:ce:inverse.
    On its domain the operator is additive. *)
Lemma aer_fit_second_subtract a b A B :
  S (t+2) a A -> S (t+2) b B ->
  G (fun j k => a j k-b j k) = (fun j k => G a j k-G b j k).
Proof.
move=> ac bc; apply: funext=> j; apply: funext=> k.
rewrite /G -sumrB; apply: eq_bigr=> r _.
have one := aer_fit_partial_pair (p j r) (q j r) (ac (source j r)).
have two := aer_fit_partial_pair (p j r) (q j r) (bc (source j r)).
by rewrite !aer_fit_partial_subtract (aer_fit_multiply_subtract (small j r) one two).
Qed.

(** Source for [aer_fit_second_lipschitz]: blueprint eq:ce:inverse.
    The difference estimate needed by the Neumann iteration
    follows by applying the same bound to the difference. *)
Theorem aer_fit_second_lipschitz a b A B M :
  S (t+2) a A -> S (t+2) b B ->
  S (t+2) (fun j k => a j k-b j k) M ->
  S t (fun j k => G a j k-G b j k) (#|I|%:R*eps*M).
Proof.
move=> ac bc diff.
by rewrite -(aer_fit_second_subtract ac bc); exact (aer_fit_second_bound diff).
Qed.
End FitSecondOrder.
