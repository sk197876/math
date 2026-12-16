(** OpenAI (2026), Lemma 7.1. Real solutions of the coefficient equations *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitIteration.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRealIteration.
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
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation aug := (@aer_fit_augmented R m).
Local Notation inv := (@aer_fit_resolvent R m).
Variables (J : Type) (t : int).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J t).
Local Notation half := (1/2:R).
Local Notation null := (fun _ : J => zero).
Local Notation sub a b := (fun j k => a j k-b j k).
Local Notation conjf a := (fun j => star (a j)).


(** Source for [aer_fit_real_system]: blueprint eq:ce:inverse.
    The usual symmetry of the Fourier coefficients is
    imposed in each component. *)
Definition aer_fit_real_system (a : field) := forall j, star (a j) = a j.
Local Notation real := aer_fit_real_system.

Variables (T : field -> field) (A : R).
Hypotheses (ap : 0 <= A) (initial : S (T null) (A/2))
  (lip : forall a b M, S a A -> S b A -> S (sub a b) M ->
    S (sub (T a) (T b)) (M/2))
  (preserve : forall a, S a A -> real a -> real (T a)).
Local Notation x n := (iter n T null).

(** Source for [aer_fit_real_fixed_point]: blueprint eq:ce:inverse.
    A contraction preserving real fields on its ball has
    a real fixed point. Compare the solution and its conjugate
    through the successive real iterates. *)
Theorem aer_fit_real_fixed_point :
  exists a, [ /\ S a A, real a & T a = a ].
Proof.
have [a [ac fixed]] := @aer_fit_fixed_point R m J t T A ap initial lip.
have xc n := @aer_fit_iteration_ball R m J t T A ap initial lip n.
have realn n : real (x n).
  elim: n=> [|n h].
  - by move=> j; rewrite iter0 aer_fit_star_zero.
  by rewrite iterS; exact (@preserve _ (xc n) h).
have bound n : S (sub a (x n)) (half^+n*A).
  elim: n=> [|n h].
  - rewrite expr0 mul1r iter0=> j.
    have eqn : (fun k => a j k-0) = a j by apply: funext=> k; rewrite subr0.
    by rewrite eqn.
  have le := @lip _ _ _ ac (xc n) h.
  have eqn : half^+n.+1*A = half^+n*A/2 by rewrite exprS; ring.
  by rewrite iterS eqn; rewrite fixed in le.
have same : conjf a = a.
  apply: (@aer_fit_system_separated R m J t (conjf a) a (A+A) (addr_ge0 ap ap))=> n.
  have one : S (sub (conjf a) (x n)) (half^+n*A).
    move=> j; have le := aer_fit_conjugate_bound (bound n j).
    by rewrite aer_fit_star_subtract (realn n j) in le.
  rewrite mulrDr; exact (aer_fit_system_triangle one (aer_fit_system_reverse (bound n))).
exists a; split=> // j.
exact (congr1 (fun f => f j) same).
Qed.
End FitRealIteration.
