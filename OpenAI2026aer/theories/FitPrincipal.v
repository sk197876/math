(** OpenAI (2026), Lemma 7.1. Including the diagonal Laplacian among the system terms *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPrincipal.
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
Local Notation cst := (@aer_fit_constant R m).
Local Notation lap := (@aer_fit_laplacian R m).

(** Source for [aer_fit_multiply_constant]: blueprint
    eq:ce:inverse. Only the zeroth term contributes to the sum
    when the multiplier is constant. *)
Lemma aer_fit_multiply_constant z a : mul (cst z) a = (fun k => z*a k).
Proof.
apply: funext=> k.
change (@aer_fit_series R _ CR N gn (fun j => cst z j*a (k-j)) = z*a k).
rewrite (@aer_fit_series_finite R _ CR N gn _ [fset (0:L)]).
- by rewrite big_seq_fset1 /cst eqxx subr0.
by move=> j; rewrite !inE=> ne; rewrite /cst (negbTE ne) mul0r.
Qed.

Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation labels := ([the finType of ('I_m+I)%type]).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation G := (@aer_fit_second_order R m J I source p q c).

(** Source for [aer_fit_principal_source]: blueprint eq:ce:inverse.
    The added diagonal terms act on the output component itself. *)
Definition aer_fit_principal_source (j : J) (r : labels) :=
  if r is inr i then source j i else j.

(** Source for [aer_fit_principal_index]: blueprint eq:ce:inverse.
    The two derivative indices of a diagonal term agree. *)
Definition aer_fit_principal_index (v : J -> I -> idx) (j : J) (r : labels) :=
  match r with inl i => Some i | inr i => v j i end.

(** Source for [aer_fit_principal_coefficient]: blueprint
    eq:ce:inverse. The coefficient of each added term is one. *)
Definition aer_fit_principal_coefficient (j : J) (r : labels) :=
  if r is inr i then c j i else cst 1.

Local Notation P := (@aer_fit_second_order R m J labels aer_fit_principal_source
  (aer_fit_principal_index p) (aer_fit_principal_index q) aer_fit_principal_coefficient).

(** Source for [aer_fit_principal_bound]: blueprint eq:ce:inverse.
    A single coefficient bound covers the full system. *)
Lemma aer_fit_principal_bound t eps :
  0 <= eps -> (forall j i, W t (c j i) eps) ->
  forall j r, W t (aer_fit_principal_coefficient j r) (1+eps).
Proof.
move=> ep small j [i|i] /=.
- have bd := @aer_fit_constant_bound R m 1 t.
  have one : N 1 = 1 by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
  rewrite one in bd.
  apply: (aer_fit_wiener_order (le_refl _) _ bd).
  by rewrite lerDl.
apply: (aer_fit_wiener_order (le_refl _) _ (small j i)).
by rewrite lerDr ler01.
Qed.

(** Source for [aer_fit_principal_identity]: blueprint eq:ce:inverse.
    Split the sum into the diagonal Laplacian and the small
    perturbation used in the Neumann iteration. *)
Theorem aer_fit_principal_identity (a : field) j k :
  P a j k = lap (a j) k+G a j k.
Proof.
rewrite /P /lap big_sumType /=.
congr (_+_); apply: eq_bigr=> i _.
by rewrite aer_fit_multiply_constant mul1r.
Qed.
End FitPrincipal.
