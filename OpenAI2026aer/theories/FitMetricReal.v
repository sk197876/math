(** OpenAI (2026), Lemma 7.1. The inverse metric of a real graph *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitIdentity FitMatrixInverse FitGramFormula FitMetric FitConjugate FitStar.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMetricReal.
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
Local Notation star := (@aer_fit_conjugate R m).
Local Notation starM a := (fun i j => star (a i j)).
Local Notation conjM a := (\matrix_(i,j) conjugate (a i j)).


(** Source for [aer_fit_real_matrix]: blueprint ce:fit.
    Require reality of each entry. *)
Definition aer_fit_real_matrix p q (a : matrix p q) :=
  forall i j, star (a i j) = a i j.
Local Notation real := aer_fit_real_matrix.

(** Source for [aer_fit_reflect]: blueprint ce:fit.
    Conjugate the entries without interchanging indices. *)
Definition aer_fit_reflect p q (Z : 'M[C]_(p,q)) :=
  \matrix_(i<p,j<q) conjugate (Z i j).
Local Notation reflectM := aer_fit_reflect.

(** Source for [aer_fit_reflect_product]: blueprint ce:fit.
    Conjugation of the entries is multiplicative. *)
Lemma aer_fit_reflect_product p q r (Z : 'M[C]_(p,q)) (Y : 'M[C]_(q,r)) :
  reflectM (Z *m Y) = reflectM Z *m reflectM Y.
Proof.
apply/matrixP=> i j; rewrite !mxE.
elim/big_ind2: _=> [|a b c y ac by0|h _] //.
- by rewrite -[0](@rmorph0 _ _ emb) conjugate_real.
- by rewrite conjugate_add ac by0.
by rewrite !mxE conjugate_mul.
Qed.

(** Source for [aer_fit_reflect_metric]: blueprint ce:fit.
    The metric is a real polynomial in the slope entries. *)
Lemma aer_fit_reflect_metric (Z : 'M[C]_(l,m)) :
  reflectM (gram Z) = gram (reflectM Z).
Proof.
have unit0 : reflectM unit = unit.
  apply/matrixP=> i j; rewrite !mxE.
  case: (i == j)=> /=.
  - by rewrite -[1](@rmorph1 _ _ emb) conjugate_real.
  change (conjugate (0:C) = 0).
  by rewrite -[0](@rmorph0 _ _ emb) conjugate_real.
have plus0 X Y : reflectM (X+Y) = reflectM X+reflectM Y :> 'M[C]_m
  by apply/matrixP=> i j; rewrite !mxE conjugate_add.
have transpose : reflectM (Z^T) = (reflectM Z)^T
  by apply/matrixP=> i j; rewrite !mxE.
by rewrite plus0 unit0 aer_fit_reflect_product transpose.
Qed.

(** Source for [aer_fit_reflect_inverse]: blueprint ce:fit.
    A real slope has a real inverse metric by uniqueness
    of the matrix inverse. *)
Lemma aer_fit_reflect_inverse (Z : 'M[C]_(l,m)) (G : 'M[C]_m) :
  reflectM Z = Z -> gram Z *m G = unit -> reflectM G = G.
Proof.
move=> realZ solve.
have unit0 : reflectM unit = unit.
  apply/matrixP=> i j; rewrite !mxE.
  case: (i == j)=> /=.
  - by rewrite -[1](@rmorph1 _ _ emb) conjugate_real.
  change (conjugate (0:C) = 0).
  by rewrite -[0](@rmorph0 _ _ emb) conjugate_real.
have right := congr1 (@reflectM m m) solve.
rewrite aer_fit_reflect_product aer_fit_reflect_metric unit0 realZ in right.
have left := (aer_fit_inverse_symmetric solve).2.
by rewrite -[reflectM G]mul1mx -left -mulmxA right mulmx1.
Qed.

Hypothesis tp : 0 <= t.

(** Source for [aer_fit_real_matrix_value]: blueprint ce:fit.
    A real matrix field has real values. *)
Lemma aer_fit_real_matrix_value p q (a : matrix p q) A x :
  MB t a A -> real a -> reflectM (ev a x) = ev a x.
Proof.
move=> ac fixed; apply/matrixP=> i j; rewrite !mxE.
by rewrite -(aer_fit_conjugate_value x tp (ac i j)) (fixed i j).
Qed.

(** Source for [aer_fit_metric_real]: blueprint ce:fit.
    Transfer reality of the inverse metric entries back to
    Fourier coefficients. *)
Theorem aer_fit_metric_real (a : slope) G A :
  MB t a A -> real a -> aer_fit_metric t a G A -> real G.
Proof.
move=> ac fixed [gc _ solve] i j.
apply: (proj2 (aer_fit_real_identity tp (gc i j)))=> x _.
have realX := aer_fit_real_matrix_value x ac fixed.
have same := aer_fit_reflect_inverse realX (solve x).
by have := congr1 (fun F : 'M[C]_m => F i j) same; rewrite !mxE.
Qed.

(** Source for [aer_fit_matrix_real_product]: blueprint ce:fit.
    Matrix multiplication of real Fourier fields preserves
    the real form. *)
Lemma aer_fit_matrix_real_product p q r (a : matrix p q) (b : matrix q r) A B :
  MB t a A -> MB t b B -> real a -> real b -> real (mm a b).
Proof.
move=> ac bc fixeda fixedb i j.
rewrite /mm (aer_fit_star_sum (fun h => mul (a i h) (b h j))).
apply: funext=> k; apply: eq_bigr=> h _.
have ai : W `|t| (a i h) A by rewrite (ger0_norm tp); exact (ac _ _).
by rewrite (aer_fit_conjugate_product ai (bc h j)) (fixeda i h) (fixedb h j).
Qed.
End FitMetricReal.
