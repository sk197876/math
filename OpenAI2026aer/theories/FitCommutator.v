(** OpenAI (2026), Lemma 7.1. Powers of a single interior cut-off *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import NormGeometricIncrementLimit NormGeometricLimitError
  GeometricUniformTail.
From OpenAI2026aer Require Import FitWeight FitWiener FitIteration.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitCommutator.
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
Variable J : Type.
Local Notation field := (J -> coeff).
Local Notation W := (@aer_fit_wiener R m).
Local Notation S := (@aer_fit_system R m J).

(** Source for [aer_fit_pairs]: blueprint eq:ce:inverse.
    Count unordered pairs among the factors in a power. *)
Fixpoint aer_fit_pairs (n : nat) : nat :=
  if n is p.+1 then (aer_fit_pairs p+p)%N else 0%N.
Local Notation pairs := aer_fit_pairs.

(** Source for [aer_fit_combination]: blueprint eq:ce:inverse.
    Use natural multiplicities for the two commutator terms. *)
Definition aer_fit_combination (p q : nat) (a b : field) : field :=
  fun j k => p%:R*a j k-q%:R*b j k.
Local Notation mix := aer_fit_combination.

(** Source for [aer_fit_combination_bound]: blueprint eq:ce:inverse.
    The estimate holds at every signed order. *)
Lemma aer_fit_combination_bound t p q a b A B :
  S t a A -> S t b B -> S t (mix p q a b) (p%:R*A+q%:R*B).
Proof.
move=> ac bc j.
have rate (n : nat) : N (n%:R:C) = n%:R
  by rewrite -(@rmorph_nat _ _ emb n) complex_modulus_real ger0_norm ?ler0n.
have low := aer_fit_wiener_subtract (aer_fit_wiener_scale (p%:R:C) (ac j))
  (aer_fit_wiener_scale (q%:R:C) (bc j)).
by rewrite !rate in low.
Qed.

Variables (P B U V : field -> field) (a : field).
Local Notation x n := (iter n B a).
Variable t : int.
Hypotheses (zero : forall j k, B (P a) j k = 0)
  (first : forall n j k, P (x n.+1) j k = B (P (x n)) j k+U (x n) j k)
  (second : forall n j k, U (x n.+1) j k = B (U (x n)) j k+V (x n) j k)
  (third : forall n, B (V (x n)) = V (x n.+1))
  (boundedU : forall n, exists M, S t (U (x n)) M)
  (boundedV : forall n, exists M, S t (V (x n)) M)
  (linear : forall p q f g A D, S t f A -> S t g D ->
    B (mix p q f g) = mix p q (B f) (B g)).

(** Source for [aer_fit_power_equation]: blueprint eq:ce:inverse.
    For a second-order operator P the third commutator with
    multiplication B vanishes. Express the first commutator
    on the highest available power and the second on the
    preceding power. This permits one fixed cut-off throughout
    the interior regularity argument. *)
Theorem aer_fit_power_equation (n : nat) :
  P (x n.+1) = mix n.+1 (pairs n.+1) (U (x n)) (V (x n.-1)).
Proof.
elim: n=> [|n ih].
- apply: funext=> j; apply: funext=> k.
  by rewrite first zero add0r /mix /= mul1r mul0r subr0.
have [A ac] := boundedU n.
have [D dc] := boundedV n.-1.
apply: funext=> j; apply: funext=> k.
rewrite first ih (@linear _ _ _ _ _ _ ac dc) /mix.
have eqn : (n.+2%:R:C) = n.+1%:R+1 by rewrite -addn1 natrD.
have count : ((pairs n.+2)%:R:C) = (pairs n.+1)%:R+n.+1%:R
  by rewrite -natrD.
rewrite count eqn (second n j k).
clear eqn count; case: n ac dc ih=> [|n] ac dc ih.
- have z : ((pairs 1)%:R:C) = 0 by [].
  by rewrite z /=; ring.
by rewrite (third n) /=; ring.
Qed.
End FitCommutator.
