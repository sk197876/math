(** OpenAI (2026), Lemma 7.1. The small coefficients in the equation of comparison *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator FitMetric FitDrift.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGraphSecant.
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


(** Source for [aer_fit_graph_drift]: blueprint ce:fit.
    Only the Hessian of the second graph occurs in this
    choice of the comparison formula. *)
Definition aer_fit_graph_drift (f g : field) (G H : base) j :=
  drift (A f) (A g) G H (D g j).
Local Notation B := aer_fit_graph_drift.

(** Source for [aer_fit_secant]: blueprint ce:fit.
    Assemble the coefficient perturbation of the Laplacian. *)
Definition aer_fit_secant (f g : field) (G H : base) :=
  coeffs (sub G (@Id m)) (B f g G H).

(** Source for [aer_fit_secant_size]: blueprint ce:fit.
    Add the bounds for the principal and first-order terms. *)
Definition aer_fit_secant_size (a : R) :=
  M*(L0*(a*a)*2)+8*M^+3*a^+2.

(** Source for [aer_fit_secant_stability]: blueprint ce:fit.
    The two terms bound the Lipschitz constants of the
    principal and first-order coefficients. *)
Definition aer_fit_secant_stability (a : R) :=
  8*M^+2*L0*a+(4*M^+3*a+32*M^+5*L0*a^+3).

Variables (a : R) (f g : field) (G H : base).
Local Notation K := (aer_fit_secant_size a).
Local Notation K1 := (aer_fit_secant_stability a).
Hypotheses (tp : 0 <= t) (fc : S (t+2) f a) (gc : S (t+2) g a)
  (gf : measureG (A f) G a) (hg : measureG (A g) H a).

(** Source for [aer_fit_secant_bounds]: blueprint ce:fit.
    The two groups satisfy a common quadratic bound. *)
Lemma aer_fit_secant_bounds :
  MB t (sub G (@Id m)) K /\ forall j, MB t (B f g G H j) K.
Proof.
have [first bound _] := gf.
have [second0 _ _] := hg.
have fa := aer_fit_slope_bound fc.
have ga := aer_fit_slope_bound gc.
have full j := aer_fit_drift_bound tp fa ga first second0 (aer_fit_hessian_bound j gc).
split.
- have le : M*(L0*(a*a)*2) <= K.
    rewrite /K lerDl; apply: mulr_ge0; last exact: sqr_ge0.
    by apply: mulr_ge0; [exact: ler0n|apply: exprn_ge0; exact: ler0n].
  by move=> i j; exact (aer_fit_wiener_order (le_refl _) le (bound i j)).
have le : 8*M^+3*a^+2 <= K.
  rewrite /K lerDr; apply: mulr_ge0; first exact: ler0n.
  apply: mulr_ge0; last exact: ler0n.
  by apply: mulr_ge0; [exact: ler0n|rewrite -expr2 sqr_ge0].
by move=> j i h; exact (aer_fit_wiener_order (le_refl _) le (full j i h)).
Qed.

(** Source for [aer_fit_secant_bound]: blueprint ce:fit.
    The estimate holds for every label of the system. *)
Lemma aer_fit_secant_bound :
  forall j r, W t (aer_fit_secant f g G H j r) K.
Proof.
have [principal lower] := aer_fit_secant_bounds.
exact (aer_fit_graph_coefficient_bound principal lower).
Qed.

(** Source for [aer_fit_secant_increment]: blueprint ce:fit.
    Subtract the coefficients at the second graph. Each
    coefficient difference is bounded by the difference
    of the graphs in the solution norm. *)
Theorem aer_fit_secant_increment U :
  0 <= a -> 0 <= U -> S (t+2) (diff f g) U ->
  forall j r, W t (fun k => aer_fit_secant f g G H j r k-
    aer_fit_secant g g H H j r k) (K1*U).
Proof.
move=> ap up change.
have fa := aer_fit_slope_bound fc.
have ga := aer_fit_slope_bound gc.
have delta := aer_fit_slope_increment change.
have principal := aer_fit_metric_difference tp fa ga gf hg delta.
have prior j := aer_fit_drift_difference tp fa ga gf hg (aer_fit_hessian_bound j gc) delta.
have emp : 0 <= 8*M^+2*L0*a.
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 8) (sqr_ge0 M)) (ler0n R l)) ap).
have mp : 0 <= M := ler0n _ _.
have lp : 0 <= L0 := ler0n _ _.
have rest : 0 <= 4*M^+3*a+32*M^+5*L0*a^+3.
  exact (addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 4) (exprn_ge0 3 mp)) ap)
    (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 32) (exprn_ge0 5 mp)) lp) (exprn_ge0 3 ap))).
move=> j [p|p] /=.
- have le : M*(M*(2*(L0*(a*U)+L0*(U*a)))*2) <= K1*U.
    rewrite /K1 [in leRHS]mulrDl.
    have eqn : M*(M*(2*(L0*(a*U)+L0*(U*a)))*2) = 8*M^+2*L0*a*U by ring.
    by rewrite eqn lerDl; exact: mulr_ge0.
  have id (u v w : C) : u-w-(v-w) = u-v by ring.
  have same : (fun k => G p.1 p.2 k-Id p.1 p.2 k-(H p.1 p.2 k-Id p.1 p.2 k)) =
      (fun k => G p.1 p.2 k-H p.1 p.2 k) by apply: funext=> k; exact: id.
  rewrite same; exact (aer_fit_wiener_order (le_refl _) le (principal p.1 p.2)).
have le : (4*M^+3*a+32*M^+5*L0*a^+3)*U <= K1*U
  by rewrite /K1 [in leRHS]mulrDl lerDr; exact: mulr_ge0.
have same : (fun k => -B f g G H j p.2 p.1 k- -B g g H H j p.2 p.1 k) =
    (fun k => -(B f g G H j p.2 p.1 k-B g g H H j p.2 p.1 k))
  by apply: funext=> k; rewrite opprB opprK addrC.
rewrite same; exact (aer_fit_wiener_order (le_refl _) le
  (aer_fit_wiener_negate (prior j p.2 p.1))).
Qed.
End FitGraphSecant.
