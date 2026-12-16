(** OpenAI (2026), Lemma 7.1. Matrix products of Fourier series *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMatrix.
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


(** Source for [aer_fit_matrix_bound]: blueprint eq:ce:inverse.
    The same bound is used for every entry. *)
Definition aer_fit_matrix_bound (t : int) p q (a : matrix p q) A :=
  forall i j, W t (a i j) A.
Local Notation MB := aer_fit_matrix_bound.

(** Source for [aer_fit_matrix_value]: blueprint eq:ce:inverse.
    Assemble the values in the coordinate bases. *)
Definition aer_fit_matrix_value p q (a : matrix p q) (x : E) :=
  \matrix_(i<p,j<q) V (a i j) x.
Local Notation ev := aer_fit_matrix_value.

(** Source for [aer_fit_matrix_product]: blueprint eq:ce:inverse.
    Composition uses convolution in the coefficient variable. *)
Definition aer_fit_matrix_product p q r (a : matrix p q) (b : matrix q r)
    (i : 'I_p) (j : 'I_r) (k : L) :=
  \sum_(h<q) mul (a i h) (b h j) k.
Local Notation prod := aer_fit_matrix_product.

(** Source for [aer_fit_matrix_unit]: blueprint eq:ce:inverse.
    Use the constant matrix identity. *)
Definition aer_fit_matrix_unit p (i j : 'I_p) := cst ((i == j)%:R).
Local Notation Id := aer_fit_matrix_unit.

Variable t : int.
Hypothesis tp : 0 <= t.

(** Source for [aer_fit_matrix_unit_bound]: blueprint eq:ce:inverse.
    The identity has bound one at every order. *)
Lemma aer_fit_matrix_unit_bound p : MB t (@Id p) 1.
Proof.
move=> i j.
have le : N ((i == j)%:R) <= 1.
  case: (i == j)=> /=.
  - by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
  by rewrite (real_seminorm_zero gn.1) ler01.
exact (aer_fit_wiener_order (le_refl _) le (@aer_fit_constant_bound R m _ t)).
Qed.

(** Source for [aer_fit_matrix_unit_value]: blueprint eq:ce:inverse.
    Evaluating the constant matrix recovers the identity. *)
Lemma aer_fit_matrix_unit_value p x : ev (@Id p) x = 1%:M.
Proof.
by apply/matrixP=> i j; rewrite !mxE /Id aer_fit_value_constant.
Qed.

(** Source for [aer_fit_matrix_transpose]: blueprint eq:ce:inverse.
    Transposition commutes with evaluation. *)
Lemma aer_fit_matrix_transpose p q (a : matrix p q) x :
  ev (tr a) x = (ev a x)^T.
Proof. by apply/matrixP=> i j; rewrite !mxE. Qed.

(** Source for [aer_fit_matrix_add]: blueprint eq:ce:inverse.
    Evaluate a sum of two matrices. *)
Lemma aer_fit_matrix_add p q (a b : matrix p q) A B x :
  MB t a A -> MB t b B -> ev (plus a b) x = ev a x+ev b x.
Proof.
by move=> ac bc; apply/matrixP=> i j; rewrite !mxE (aer_fit_value_add x tp (ac i j) (bc i j)).
Qed.

(** Source for [aer_fit_matrix_subtract]: blueprint eq:ce:inverse.
    Evaluate a difference of two matrices. *)
Lemma aer_fit_matrix_subtract p q (a b : matrix p q) A B x :
  MB t a A -> MB t b B -> ev (sub a b) x = ev a x-ev b x.
Proof.
by move=> ac bc; apply/matrixP=> i j; rewrite !mxE
  (aer_fit_value_subtract x tp (ac i j) (bc i j)).
Qed.

(** Source for [aer_fit_matrix_product_bound]: blueprint eq:ce:inverse.
    The only dimension factor in a matrix product is the
    common dimension. *)
Lemma aer_fit_matrix_product_bound p q r (a : matrix p q) (b : matrix q r) A B :
  MB t a A -> MB t b B -> MB t (prod a b) (q%:R*(A*B)).
Proof.
move=> ac bc i j.
have each h := aer_fit_multiply_smooth tp (ac i h) (bc h j).
have bound := @aer_fit_wiener_uniform_sum R m [the finType of 'I_q] t
  (fun h => mul (a i h) (b h j)) _ each.
by rewrite card_ord in bound.
Qed.

(** Source for [aer_fit_matrix_product_value]: blueprint eq:ce:inverse.
    Evaluating a product gives ordinary matrix multiplication. *)
Lemma aer_fit_matrix_product_value p q r (a : matrix p q) (b : matrix q r) A B x :
  MB t a A -> MB t b B -> ev (prod a b) x = ev a x *m ev b x.
Proof.
move=> ac bc; apply/matrixP=> i j; rewrite !mxE /prod.
have each h := aer_fit_multiply_smooth tp (ac i h) (bc h j).
rewrite (@aer_fit_value_sum R m t tp [the finType of 'I_q]
  (fun h => mul (a i h) (b h j)) (fun _ => A*B) x each).
by apply: eq_bigr=> h _; rewrite !mxE (aer_fit_value_multiply x tp (ac i h) (bc h j)).
Qed.
End FitMatrix.
