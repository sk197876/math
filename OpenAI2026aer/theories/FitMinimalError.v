(** OpenAI (2026), Lemma 7.1. The quadratic error of linearisation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator FitMetric FitDrift
  FitGramFormula FitSecantFormula FitGraphTrace FitGraphSecant FitIdentity FitMinimalEquation.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMinimalError.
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
Local Notation P := (@aer_fit_nonlinear R m l).
Local Notation pairs := (#|labels|%:R:R).
Local Notation L1 := (@aer_fit_graph_operator R m l).
Variables (f g : field) (G H : base) (a : R).
Hypotheses (fc : S (t+2) f a) (gc : S (t+2) g a)
  (gf : measureG (A f) G a) (hg : measureG (A g) H a).
Local Notation C0 := (coeff0 f g G H).
Local Notation C1 := (coeff0 g g H H).
Local Notation Q := (sec f g G H).
Local Notation Q0 := (sec g g H H).


(** Source for [aer_fit_secant_identity]: blueprint ce:fit.
    Recover the coefficient identity from its values on the
    open period cube. No boundary condition is imposed on
    the smaller physical balls. *)
Theorem aer_fit_secant_identity :
  diff (P f G) (P g H) = Q (diff f g).
Proof.
have first0 := aer_fit_nonlinear_bound tp fc gf.
have second0 := aer_fit_nonlinear_bound tp gc hg.
have change : S (t+2) (diff f g) (a+a)
  by move=> i; exact (aer_fit_wiener_subtract (fc i) (gc i)).
have small j r : W `|t| (C0 j r) (K a)
  by rewrite (ger0_norm tp); exact (aer_fit_secant_bound tp fc gc gf hg _ _).
have terms := @aer_fit_second_bound R m 'I_l labels source first second
  _ t (K a) small _ _ change.
apply: funext=> j.
have each i := @aer_fit_hessian_bound R m l t _ _ j change i i.
have diag := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun i => D (diff f g) j i i) _ each.
have bound := aer_fit_wiener_add diag (terms j).
apply: (aer_fit_equal_coefficients tp
  (aer_fit_wiener_subtract (first0 j) (second0 j)) bound)=> x _.
rewrite (aer_fit_value_subtract x tp (first0 j) (second0 j)).
exact (aer_fit_secant_value tp j x fc gc gf hg).
Qed.

(** Source for [aer_fit_nonlinear_difference]: blueprint ce:fit.
    Subtracting the Laplacian leaves a perturbation with
    a small Lipschitz constant. *)
Theorem aer_fit_nonlinear_difference U :
  S (t+2) (diff f g) U ->
  S t (fun j k => P f G j k-P g H j k-lap (diff f g j) k) (pairs*K a*U).
Proof.
move=> diff0.
have small j r : W `|t| (C0 j r) (K a)
  by rewrite (ger0_norm tp); exact (aer_fit_secant_bound tp fc gc gf hg _ _).
have terms := @aer_fit_second_bound R m 'I_l labels source first second
  _ t (K a) small _ _ diff0.
move=> j.
have eqn : (fun k => P f G j k-P g H j k-lap (diff f g j) k) =
    S0 C0 (diff f g) j.
  apply: funext=> k.
  have hit := congr1 (fun z => z j k) aer_fit_secant_identity.
  by rewrite hit /Q /equation /aer_fit_elliptic addrAC subrr add0r.
by rewrite eqn.
Qed.

(** Source for [aer_fit_linearisation_error]: blueprint ce:fit.
    The second-order estimate follows from the secant equation
    and the Lipschitz bound for its coefficients. The equation
    obtained on the diagonal is the Jacobi equation in vertical
    graph coordinates. *)
Theorem aer_fit_linearisation_error U :
  0 <= a -> 0 <= U -> S (t+2) (diff f g) U ->
  S t (diff (diff (P f G) (P g H)) (Q0 (diff f g)))
    (pairs*(K1 a*U)*U).
Proof.
move=> ap up change.
have cb := aer_fit_secant_bound tp fc gc gf hg.
have cd := aer_fit_secant_bound tp gc gc hg hg.
pose c := fun j r k => C0 j r k-C1 j r k.
have small j r : W `|t| (c j r) (K1 a*U).
  rewrite (ger0_norm tp).
  exact (aer_fit_secant_increment tp fc gc gf hg ap up change _ _).
have terms := @aer_fit_second_bound R m 'I_l labels source first second
  c t (K1 a*U) small _ _ change.
move=> j.
have eqn : (fun k => P f G j k-P g H j k-Q0 (diff f g) j k) = S0 c (diff f g) j.
  apply: funext=> k.
  have hit := congr1 (fun z => z j k) aer_fit_secant_identity.
  rewrite hit /Q /Q0 /equation /aer_fit_elliptic.
  have cancel (u v w : C) : u+v-(u+w) = v-w by ring.
  rewrite cancel /aer_fit_second_order -sumrB.
  apply: eq_bigr=> r _.
  have rc : W t (row (diff f g) j r) U :=
    aer_fit_partial_pair _ _ (change _).
  have rc' : W `|t| (row (diff f g) j r) U by rewrite ger0_norm.
  rewrite (aer_fit_multiply_commute tp (cb j r) rc)
    (aer_fit_multiply_commute tp (cd j r) rc)
    (aer_fit_multiply_commute tp (aer_fit_wiener_subtract (cb j r) (cd j r)) rc).
  by rewrite (aer_fit_multiply_subtract rc' (cb j r) (cd j r)).
by rewrite eqn.
Qed.
End FitMinimalError.
