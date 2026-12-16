(** OpenAI (2026), Lemma 7.1. Identifying the equation of the displacement *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator FitMetric FitDrift
  FitGramFormula FitSecantFormula FitGraphTrace FitGraphSecant FitIdentity FitDriftFormula FitJacobiProduct.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGraphFlux.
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
Local Notation A := (@aer_fit_slope R m l).
Local Notation D := (@aer_fit_hessian R m l).
Local Notation labels := ([the finType of (('I_m * 'I_m)+('I_m * 'I_l))%type]).
Local Notation idx := (option 'I_m).
Local Notation part := (@aer_fit_partial R m).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation Zero := (fun (_ : 'I_l) (_ : L) => (0:C)).
Local Notation source := (@aer_fit_graph_source m l).
Local Notation first := (@aer_fit_graph_first m l).
Local Notation second := (@aer_fit_graph_second m l).
Local Notation row f j r := (part (first j r) (part (second j r) (f (source j r)))).
Local Notation coeffs := (@aer_fit_graph_coefficient R m l).
Local Notation equation := (@aer_fit_graph_operator R m l).
Local Notation measureG := (@aer_fit_metric R m l t).
Local Notation drift := (@aer_fit_drift_series R m l).
Local Notation M := (m%:R:R).
Local Notation L0 := (l%:R:R).
Local Notation B := (@aer_fit_graph_drift R m l).
Local Notation K := (@aer_fit_secant_size R m l).
Local Notation K1 := (@aer_fit_secant_stability R m l).
Local Notation coeff0 := (@aer_fit_secant R m l).
Local Notation S0 c := (@aer_fit_second_order R m 'I_l labels source first second c).
Local Notation sec f g G H := (equation G (B f g G H)).
Local Notation noDrift := (fun (_ : 'I_l) (_ : 'I_l) (_ : 'I_m) => zero).
Hypothesis tp : 0 <= t.

Variables (f : field) (G : base) (a : R).
Hypotheses (fc : S (t+2) f a) (gf : measureG (A f) G a).
Local Notation term r := (mm (A f) (mm G (D f r))).
Local Notation size := (M*(a*(M*(2*a)))).


(** Source for [aer_fit_graph_flux]: blueprint ce:fit.
    Before dividing by the smooth projected density use the
    drift with only one inverse metric factor. *)
Definition aer_fit_graph_flux (r h : 'I_l) (i : 'I_m) k :=
  -(term r h i k+term r h i k).
Local Notation Z := aer_fit_graph_flux.

(** Source for [aer_fit_graph_flux_bound]: blueprint ce:fit.
    Both factors involving the graph are small. *)
Lemma aer_fit_graph_flux_bound r : MB t (Z r) (size+size).
Proof.
have [gc _ _] := gf.
have pair := aer_fit_matrix_product_bound tp gc (aer_fit_hessian_bound r fc).
have total := aer_fit_matrix_product_bound tp (aer_fit_slope_bound fc) pair.
by move=> h i; exact (aer_fit_wiener_negate (aer_fit_wiener_add (total h i) (total h i))).
Qed.

(** Source for [aer_fit_graph_flux_value]: blueprint ce:fit.
    Evaluation gives the drift acting on one row of the
    horizontal flux. *)
Lemma aer_fit_graph_flux_value r x :
  ev (Z r) x = aer_fit_flux_drift (ev (A f) x) (ev G x) (ev (D f r) x).
Proof.
have [gc _ _] := gf.
have dc := aer_fit_hessian_bound r fc.
have ac := aer_fit_slope_bound fc.
have pair := aer_fit_matrix_product_bound tp gc dc.
have total := aer_fit_matrix_product_bound tp ac pair.
rewrite /aer_fit_flux_drift -(aer_fit_matrix_product_value tp x gc dc)
  -(aer_fit_matrix_product_value tp x ac pair).
apply/matrixP=> h i; rewrite /ev !mxE /Z.
by rewrite (aer_fit_value_negate tp x (aer_fit_wiener_add (total h i) (total h i)))
  (aer_fit_value_add x tp (total h i) (total h i)).
Qed.

(** Source for [aer_fit_hessian_value_symmetric]: blueprint ce:fit.
    The symmetry of the two Fourier multipliers passes to
    the evaluated Hessian. *)
Lemma aer_fit_hessian_value_symmetric (b : field) j x :
  (ev (D b j) x)^T = ev (D b j) x.
Proof.
by rewrite -(@aer_fit_matrix_transpose R m m m (D b j) x) aer_fit_hessian_symmetric.
Qed.

(** Source for [aer_fit_displacement_trace]: blueprint ce:fit.
    The pointwise operator obtained by the product rule is
    the differential of the nonlinear graph equation. *)
Theorem aer_fit_displacement_trace (v : field) U j x :
  S (t+2) v U ->
  V (sec f f G G v j) x =
    @aer_fit_displacement_value R m G [the finType of 'I_l] Z v j x.
Proof.
move=> vc.
have [gc _ invert] := gf.
have [principal lower] := aer_fit_secant_bounds tp fc fc gf gf.
have ac := aer_fit_slope_bound fc.
have dc := aer_fit_hessian_bound j fc.
have [sym _] := aer_fit_inverse_symmetric (invert x).
have drift0 := @aer_fit_flux_drift_trace C m l
  (ev (A f) x) (ev (A v) x) (ev G x) (ev (D f j) x)
  sym (aer_fit_hessian_value_symmetric f j x).
rewrite -(aer_fit_graph_flux_value j x) in drift0.
rewrite (aer_fit_graph_trace tp j x principal lower vc) /B
  (aer_fit_drift_value tp x ac ac gc gc dc) -drift0 /aer_fit_displacement_value.
congr (_+_).
- rewrite /mxtrace; apply: eq_bigr=> i _; rewrite mxE.
  apply: eq_bigr=> h _.
  have swap := congr1 (fun X : 'M[C]_m => X i h)
    (aer_fit_hessian_value_symmetric v j x).
  rewrite /= mxE in swap.
  by rewrite swap /ev !mxE.
apply: eq_bigr=> h _; apply: eq_bigr=> i _.
rewrite /ev mxE; congr (_*_).
by apply: eq_bigr=> r _; rewrite !mxE.
Qed.
End FitGraphFlux.
