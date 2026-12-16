(** OpenAI (2026), Lemma 7.1. Minimal graphs and their exact comparison equation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator FitMetric FitDrift
  FitGramFormula FitSecantFormula FitGraphTrace FitGraphSecant FitIdentity.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMinimalEquation.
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


(** Source for [aer_fit_nonlinear]: blueprint ce:fit.
    In coordinates the vertical equations consist of a
    contraction of each Hessian with the inverse metric. *)
Definition aer_fit_nonlinear (f : field) (G : base) :=
  equation G noDrift f.
Local Notation P := aer_fit_nonlinear.

(** Source for [aer_fit_nonlinear_bound]: blueprint ce:fit.
    The principal perturbation has size at most the common
    comparison bound. *)
Lemma aer_fit_nonlinear_bound f G a :
  S (t+2) f a -> measureG (A f) G a ->
  S t (P f G) (M*a+#|labels|%:R*K a*a).
Proof.
move=> fc gf.
have [primary _] := aer_fit_secant_bounds tp fc fc gf gf.
have drift0 : forall j, MB t (noDrift j) (K a).
  move=> j i h.
  have le := aer_fit_wiener_nonnegative (primary h h).
  exact (aer_fit_wiener_order (le_refl _) le (@aer_fit_wiener_zero R m t)).
have cc := aer_fit_graph_coefficient_bound primary drift0.
have smooth j r : W `|t| (coeffs (sub G (@Id m)) noDrift j r) (K a)
  by rewrite (ger0_norm tp); exact (cc _ _).
have terms := @aer_fit_second_bound R m 'I_l labels source first second
  _ t (K a) smooth f a fc.
move=> j.
have each i := @aer_fit_hessian_bound R m l t f a j fc i i.
have diag := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun i => D f j i i) a each.
rewrite card_ord in diag.
exact (aer_fit_wiener_add diag (terms j)).
Qed.

(** Source for [aer_fit_nonlinear_trace]: blueprint ce:fit.
    The Fourier expression evaluates to the minimal graph
    operator in nondivergence form. *)
Lemma aer_fit_nonlinear_trace f G a j x :
  S (t+2) f a -> measureG (A f) G a ->
  V (P f G j) x = \tr (ev G x *m ev (D f j) x).
Proof.
move=> fc gf.
have [primary _] := aer_fit_secant_bounds tp fc fc gf gf.
have drift0 : forall j, MB t (noDrift j) (K a).
  move=> j0 i h.
  have le := aer_fit_wiener_nonnegative (primary h h).
  exact (aer_fit_wiener_order (le_refl _) le (@aer_fit_wiener_zero R m t)).
have nil : ev (noDrift j) x = 0 by apply/matrixP=> i h; rewrite !mxE aer_fit_value_zero.
by rewrite /P (aer_fit_graph_trace tp j x primary drift0 fc) nil trmx0 mul0mx mxtrace0 subr0.
Qed.

(** Source for [aer_fit_secant_value]: blueprint ce:fit.
    At every point the difference of the two equations is
    the comparison operator applied to the difference of
    the graphs. *)
Lemma aer_fit_secant_value f g G H a j x :
  S (t+2) f a -> S (t+2) g a ->
  measureG (A f) G a -> measureG (A g) H a ->
  V (P f G j) x-V (P g H j) x = V (sec f g G H (diff f g) j) x.
Proof.
move=> fc gc gf hg.
have [principal lower] := aer_fit_secant_bounds tp fc gc gf hg.
have change : S (t+2) (diff f g) (a+a)
  by move=> i; exact (aer_fit_wiener_subtract (fc i) (gc i)).
rewrite (aer_fit_nonlinear_trace j x fc gf) (aer_fit_nonlinear_trace j x gc hg)
  (aer_fit_graph_trace tp j x principal lower change).
have [first0 _ ga] := gf.
have [second0 _ hb] := hg.
have fa := aer_fit_slope_bound fc.
have gb := aer_fit_slope_bound gc.
have hf := aer_fit_hessian_bound j fc.
have hh := aer_fit_hessian_bound j gc.
rewrite aer_fit_hessian_subtract aer_fit_slope_subtract
  (aer_fit_matrix_subtract tp x hf hh) (aer_fit_matrix_subtract tp x fa gb)
  /B (aer_fit_drift_value tp x fa gb first0 second0 hh).
exact (aer_fit_equation_difference _ _ (ga x) (hb x)).
Qed.
End FitMinimalEquation.
