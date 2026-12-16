(** OpenAI (2026), Lemma 7.1. The trace of the comparison system *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGraphTrace.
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
Local Notation cost K := (m%:R+#|labels|%:R*K).
Hypothesis tp : 0 <= t.


(** Source for [aer_fit_value_negate]: blueprint ce:fit.
    Evaluation respects the negative sign of the drift. *)
Lemma aer_fit_value_negate a A0 x :
  W t a A0 -> V (fun k => -a k) x = -V a x.
Proof.
move=> ac.
have same : (fun k => -a k) = (fun k => 0-a k)
  by apply: funext=> k; rewrite sub0r.
by rewrite same (aer_fit_value_subtract x tp (@aer_fit_wiener_zero R m t) ac)
  aer_fit_value_zero sub0r.
Qed.

(** Source for [aer_fit_graph_trace]: blueprint ce:fit.
    Add the diagonal Laplacian back to the principal coefficient.
    The two terms are the principal and first-order parts of
    the comparison operator. *)
Theorem aer_fit_graph_trace G B K f M j x :
  MB t (sub G (@Id m)) K -> (forall r, MB t (B r) K) ->
  S (t+2) f M ->
  V (equation G B f j) x =
    \tr (ev G x *m ev (D f j) x)-\tr ((ev (B j) x)^T *m ev (A f) x).
Proof.
move=> gc bc fc.
pose g := sub G (@Id m).
pose c := coeffs g B.
have cc := aer_fit_graph_coefficient_bound gc bc.
have each (r : labels) : W t (row f j r) M.
  exact (@aer_fit_partial_pair R m t _ _ _ _ (fc (source j r))).
have terms r := aer_fit_multiply_smooth tp (cc j r) (each r).
pose v r := mul (c j r) (row f j r).
have vc := @aer_fit_wiener_uniform_sum R m labels t v _ terms.
have diag i := @aer_fit_hessian_bound R m l t f M j fc i i.
have lc := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun i => D f j i i) M diag.
have eqn : equation G B f j = (fun k => lap (f j) k+\sum_r v r k) by [].
rewrite eqn (aer_fit_value_add x tp lc vc) (aer_fit_trace_laplacian j x tp fc)
  (@aer_fit_value_sum R m t tp labels v (fun _ => K*M) x terms).
have neg i h := aer_fit_value_negate x (bc j i h).
have same : (\sum_r V (v r) x) =
    (\sum_r V (c j r) x*V (row f j r) x).
  by apply: eq_bigr=> r _; exact (aer_fit_value_multiply x tp (cc j r) (each r)).
rewrite same /c (@aer_fit_graph_rows R m l g B f j x neg).
have ic := @aer_fit_matrix_unit_bound R m t m.
have full : MB t G (K+1).
  move=> i h.
  have bd := aer_fit_wiener_add (gc i h) (ic i h).
  have hit : (fun k => G i h k-Id i h k+Id i h k) = G i h
    by apply: funext=> k; rewrite subrK.
  by rewrite -hit.
rewrite /g (aer_fit_matrix_subtract tp x full ic)
  aer_fit_matrix_unit_value mulmxBl mul1mx raddfB.
have drop (x0 y0 z0 : C) : x0+(y0-x0-z0) = y0-z0 by ring.
exact (drop _ _ _).
Qed.
End FitGraphTrace.
