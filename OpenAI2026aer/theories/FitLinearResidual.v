(** OpenAI (2026), Lemma 7.1. The linearised minimal graph operator on the local quotient *)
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
From OpenAI2026aer Require Import FitGraphFlux FitJacobi FitMomentOperator FitDensityRule
  FitRepair FitPairResidual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLinearResidual.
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
Hypotheses (fc : S (t+2) f a) (gf : @aer_fit_metric R m l (t+2) (A f) G a).
Local Notation Z := (@aer_fit_graph_flux R m l f G).
Local Notation J := [the finType of 'I_l].
Local Notation flux := (@aer_fit_moment_flux R m G).
Local Notation L1 := (@aer_fit_density_laplacian R m G).
Local Notation P0 := (@aer_fit_jacobi R m J G (sub G (@Id m)) Z).
Local Notation sq b := (mul b b).
Local Notation fourth b := (sq (sq b)).
Local Notation times a b := (fun j => mul a (b j)).


(** Source for [aer_fit_metric_lower]: blueprint eq:ce:moment.
    Discard excess regularity while retaining the same inverse
    and the same bounds. *)
Lemma aer_fit_metric_lower s t0 (g : slope) (Y : base) B0 :
  s <= t0 -> @aer_fit_metric R m l t0 g Y B0 ->
  @aer_fit_metric R m l s g Y B0.
Proof.
move=> le [gc dc inv]; split=> //.
- by move=> i j; exact (aer_fit_wiener_order le (le_refl _) (gc i j)).
by move=> i j; exact (aer_fit_wiener_order le (le_refl _) (dc i j)).
Qed.

(** Source for [aer_fit_metric_symmetric]: blueprint eq:ce:moment.
    The symmetry of the inverse at each point passes to
    its Fourier coefficients. *)
Lemma aer_fit_metric_symmetric i j : G i j = G j i.
Proof.
have pos : 0 <= t+2 := addr_ge0 tp (ler0n _ 2).
have [gc _ inv] := gf.
apply: (aer_fit_equal_coefficients pos (gc i j) (gc j i))=> x _.
have eqn := congr1 (fun P0 : 'M[C]_m => P0 j i) (aer_fit_inverse_symmetric (inv x)).1.
by rewrite /= mxE [ev _ _ i j]mxE [ev _ _ j i]mxE in eqn.
Qed.

Variables (mass z e w0 : coeff) (b : field) (A0 D0 Z0 D1 B0 eps : R).
Hypotheses (ep : 0 <= eps) (db : MB (t+2) (sub G (@Id m)) eps)
  (zb : forall r, MB t (Z r) eps)
  (ac : W (t+2) mass A0) (bc : S (t+2) b D0) (zc : W (t+2) z Z0)
  (ec : W (t+2) e D1) (wc : W (t+2) w0 B0)
  (inverse : mul z (mul mass e) = z) (inside : mul z w0 = z)
  (density : mul (fourth w0) (L1 mass) = zero)
  (moment : forall r, mul (fourth w0) (P0 b r) = zero).
Local Notation v := (times e b).
Local Notation bill := (D1*D0+D1*D0+#|J|%:R*(eps*(D1*D0))).

(** Source for [aer_fit_linear_residual]: blueprint eq:ce:moment.
    The secant operator at equal graphs agrees with the
    displacement equation. Its residual has one factor of
    the weak density flux and one of the strong displacement. *)
Theorem aer_fit_linear_residual s U :
  `|s| <= t ->
  (forall i, W s (mul (sq z) (flux mass i)) U) ->
  S s (times (sq z) (sec f f G G v)) (D1*(M*(bill*U))).
Proof.
move=> low weak.
have pos : 0 <= t+2 := addr_ge0 tp (ler0n _ 2).
have le : t <= t+2 by rewrite lerDl.
have metric := aer_fit_metric_lower le gf.
have cc j r : W `|t| (coeff0 f f G G j r) (K a).
  by rewrite ger0_norm //; exact (aer_fit_secant_bound tp fc fc metric metric j r).
have vc0 r := aer_fit_multiply_smooth pos ec (bc r).
have bd := @aer_fit_operator_bound R m 'I_l labels source first second
  (coeff0 f f G G) (K a) t cc v (D1*D0) vc0.
have [gc _ _] := gf.
apply: (@aer_fit_quotient_residual R m t tp G gc aer_fit_metric_symmetric J Z
  eps ep db zb mass z e w0 b A0 D0 Z0 D1 B0 ac bc zc ec wc inverse inside density moment
  s (sec f f G G v) _ U low bd _ weak).
move=> r x _.
exact (@aer_fit_displacement_trace R m l t tp f G a fc metric v _ r x vc0).
Qed.
End FitLinearResidual.
