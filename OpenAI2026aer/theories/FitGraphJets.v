(** OpenAI (2026), Lemma 7.1. Slopes and Hessians in horizontal coordinates *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGraphJets.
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
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation cst := (@aer_fit_constant R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation matrix p q := ('I_p -> 'I_q -> coeff).
Local Notation plus a b := (fun i j k => a i j k+b i j k).
Local Notation sub a b := (fun i j k => a i j k-b i j k).
Local Notation tr a := (fun i j => a j i).
Local Notation MB := (@aer_fit_matrix_bound R m).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation mm := (@aer_fit_matrix_product R m).
Local Notation Id := (@aer_fit_matrix_unit R m).
Variables (l : nat) (t : int).
Local Notation slope := ('I_l -> 'I_m -> coeff).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : 'M[C]_m).
Local Notation field := ('I_l -> coeff).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation S := (@aer_fit_system R m 'I_l).
Local Notation diff a b := (fun j k => a j k-b j k).


(** Source for [aer_fit_slope]: blueprint ce:fit.
    The vertical component is the row index. *)
Definition aer_fit_slope (f : field) : slope :=
  fun i j => d j (f i).
Local Notation A := aer_fit_slope.

(** Source for [aer_fit_hessian]: blueprint ce:fit.
    Use one horizontal Hessian for each vertical component. *)
Definition aer_fit_hessian (f : field) (i : 'I_l) : base :=
  fun j k => d j (d k (f i)).
Local Notation D := aer_fit_hessian.

(** Source for [aer_fit_slope_bound]: blueprint ce:fit.
    At the order of the equation a slope has one spare order. *)
Lemma aer_fit_slope_bound f M :
  S (t+2) f M -> MB t (A f) M.
Proof.
move=> fc i j.
exact (@aer_fit_partial_pair R m t None (Some j) _ _ (fc i)).
Qed.

(** Source for [aer_fit_hessian_bound]: blueprint ce:fit.
    The coefficient estimate for both derivatives uses
    the same weight. *)
Lemma aer_fit_hessian_bound f M i :
  S (t+2) f M -> MB t (D f i) M.
Proof.
move=> fc j k.
exact (@aer_fit_partial_pair R m t (Some j) (Some k) _ _ (fc i)).
Qed.

(** Source for [aer_fit_slope_subtract]: blueprint ce:fit.
    The slope of a difference is the difference of the slopes. *)
Lemma aer_fit_slope_subtract f g :
  A (diff f g) = sub (A f) (A g).
Proof.
apply: funext=> i; apply: funext=> j; apply: funext=> k.
by rewrite /A /d mulrBr.
Qed.

(** Source for [aer_fit_hessian_subtract]: blueprint ce:fit.
    Both differentiation operators preserve differences. *)
Lemma aer_fit_hessian_subtract f g i :
  D (diff f g) i = sub (D f i) (D g i).
Proof.
apply: funext=> r; apply: funext=> j; apply: funext=> k.
by rewrite /D /d !mulrBr.
Qed.

(** Source for [aer_fit_slope_increment]: blueprint ce:fit.
    A bound for the difference of the graphs controls the
    difference of the slope matrices. *)
Lemma aer_fit_slope_increment f g M :
  S (t+2) (diff f g) M -> MB t (sub (A f) (A g)) M.
Proof. by move=> bound; rewrite -aer_fit_slope_subtract; exact (aer_fit_slope_bound bound). Qed.

(** Source for [aer_fit_hessian_symmetric]: blueprint ce:fit.
    The multipliers commute. This also proves symmetry
    before passing to pointwise derivatives. *)
Lemma aer_fit_hessian_symmetric f i :
  tr (D f i) = D f i.
Proof.
apply: funext=> r; apply: funext=> j; apply: funext=> k.
by rewrite /D /d -!mulrA; ring.
Qed.
End FitGraphJets.
