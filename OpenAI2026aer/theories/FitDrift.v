(** OpenAI (2026), Lemma 7.1. Coefficients of the first derivatives in the comparison system *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitIdentity FitMatrixInverse FitGramFormula
  FitMetric FitSecantFormula.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDrift.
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
Local Notation M := (m%:R:R).
Local Notation L0 := (l%:R:R).
Hypothesis tp : 0 <= t.


(** Source for [aer_fit_drift_series]: blueprint ce:fit.
    The two terms come from the two factors in the metric
    perturbation. *)
Definition aer_fit_drift_series (a b : slope) (G H F : base) :=
  let D := mm (mm H F) G in plus (mm a (tr D)) (mm b D).
Local Notation drift := aer_fit_drift_series.

(** Source for [aer_fit_drift_bound]: blueprint ce:fit.
    The supremum of the weighted norms is quadratic in the
    size of the first and second derivatives. *)
Lemma aer_fit_drift_bound (a b : slope) (G H F : base) A :
  MB t a A -> MB t b A -> MB t G 2 -> MB t H 2 -> MB t F A ->
  MB t (drift a b G H F) (8*M^+3*A^+2).
Proof.
move=> ac bc gc hc fc.
have dc := aer_fit_matrix_product_bound tp (aer_fit_matrix_product_bound tp hc fc) gc.
have dt : MB t (tr (mm (mm H F) G)) (M*(M*(2*A)*2))
  by move=> i j; exact (dc j i).
have one := aer_fit_matrix_product_bound tp ac dt.
have two := aer_fit_matrix_product_bound tp bc dc.
move=> i j; have cap := aer_fit_wiener_add (one i j) (two i j).
have eqn : 8*M^+3*A^+2 = M*(A*(M*(M*(2*A)*2)))+M*(A*(M*(M*(2*A)*2))) by ring.
by rewrite eqn.
Qed.

(** Source for [aer_fit_drift_value]: blueprint ce:fit.
    The coefficient formula commutes with evaluation. *)
Lemma aer_fit_drift_value (a b : slope) (G H F : base) A x :
  MB t a A -> MB t b A -> MB t G 2 -> MB t H 2 -> MB t F A ->
  ev (drift a b G H F) x =
    aer_fit_drift (ev a x) (ev b x) (ev G x) (ev H x) (ev F x).
Proof.
move=> ac bc gc hc fc.
have inner := aer_fit_matrix_product_bound tp hc fc.
have dc := aer_fit_matrix_product_bound tp inner gc.
have dt : MB t (tr (mm (mm H F) G)) (M*(M*(2*A)*2))
  by move=> i j; exact (dc j i).
have one := aer_fit_matrix_product_bound tp ac dt.
have two := aer_fit_matrix_product_bound tp bc dc.
by rewrite /drift (aer_fit_matrix_add tp x one two)
  (aer_fit_matrix_product_value tp x ac dt)
  (aer_fit_matrix_product_value tp x bc dc)
  (@aer_fit_matrix_transpose R m m m (mm (mm H F) G) x)
  (aer_fit_matrix_product_value tp x inner gc)
  (aer_fit_matrix_product_value tp x hc fc).
Qed.

(** Source for [aer_fit_drift_difference]: blueprint ce:fit.
    For the error of linearisation use the estimate on the
    slope increment and the resolvent identity. *)
Theorem aer_fit_drift_difference (a b : slope) (G H F : base) A U :
  MB t a A -> MB t b A -> aer_fit_metric t a G A -> aer_fit_metric t b H A ->
  MB t F A -> MB t (sub a b) U ->
  MB t (sub (drift a b G H F) (drift b b H H F))
    ((4*M^+3*A+32*M^+5*L0*A^+3)*U).
Proof.
move=> ac bc ga hb fc diff.
have change := aer_fit_metric_difference tp ac bc ga hb diff.
have [gc _ _] := ga.
have [hc _ _] := hb.
have first := aer_fit_drift_bound ac bc gc hc fc.
have second := aer_fit_drift_bound bc bc hc hc fc.
have low : MB t (sub (drift a b G H F) (drift b b H H F))
    (8*M^+3*A^+2+8*M^+3*A^+2).
  by move=> i j; exact (aer_fit_wiener_subtract (first i j) (second i j)).
pose price := M*(M*(2*(L0*(A*U)+L0*(U*A)))*2).
pose D := mm (mm H F) G.
pose Y := mm (mm H F) (sub G H).
have inner := aer_fit_matrix_product_bound tp hc fc.
have dc := aer_fit_matrix_product_bound tp inner gc.
have yc := aer_fit_matrix_product_bound tp inner change.
have dt : MB t (tr D) (M*(M*(2*A)*2)) by move=> i j; exact (dc j i).
have yt : MB t (tr Y) (M*(M*(2*A)*price)) by move=> i j; exact (yc j i).
have one := aer_fit_matrix_product_bound tp diff dt.
have two := aer_fit_matrix_product_bound tp bc yt.
have three := aer_fit_matrix_product_bound tp bc yc.
pose h := plus (mm b (tr Y)) (mm b Y).
have hc' : MB t h (M*(A*(M*(M*(2*A)*price)))+M*(A*(M*(M*(2*A)*price))))
  by move=> i j; exact (aer_fit_wiener_add (two i j) (three i j)).
have cap : MB t (plus (mm (sub a b) (tr D)) h) ((4*M^+3*A+32*M^+5*L0*A^+3)*U).
  move=> i j; have bound := aer_fit_wiener_add (one i j) (hc' i j).
  have eqn : (4*M^+3*A+32*M^+5*L0*A^+3)*U =
      M*(U*(M*(M*(2*A)*2)))+
      (M*(A*(M*(M*(2*A)*price)))+M*(A*(M*(M*(2*A)*price)))) by rewrite /price; ring.
  by rewrite eqn.
apply: (aer_fit_matrix_transfer tp low cap)=> x.
rewrite (aer_fit_matrix_subtract tp x first second)
  (aer_fit_drift_value x ac bc gc hc fc) (aer_fit_drift_value x bc bc hc hc fc)
  (aer_fit_matrix_add tp x one hc') /h (aer_fit_matrix_add tp x two three)
  (aer_fit_matrix_product_value tp x diff dt)
  (aer_fit_matrix_product_value tp x bc yt)
  (aer_fit_matrix_product_value tp x bc yc)
  (@aer_fit_matrix_transpose R m m m D x) (@aer_fit_matrix_transpose R m m m Y x)
  (aer_fit_matrix_subtract tp x ac bc) /D /Y
  (aer_fit_matrix_product_value tp x inner gc)
  (aer_fit_matrix_product_value tp x inner change)
  (aer_fit_matrix_product_value tp x hc fc) (aer_fit_matrix_subtract tp x gc hc).
exact (aer_fit_drift_increment _ _ _ _ _).
Qed.
End FitDrift.
