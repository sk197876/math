(** OpenAI (2026), Lemma 7.1. Values of the smooth Jacobi operator on moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative FitProductValues FitMomentOperator FitFluxValues FitDensityRule
  FitIteration FitResolvent FitJacobi.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitJacobiValue.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation M := (m%:R:R).
Variable t : int.
Hypothesis tp : 0 <= t.
Variable G : base.
Local Notation flux := (@aer_fit_moment_flux R m G).
Variable B : R.
Hypothesis gb : forall i j, W (t+2) (G i j) B.
Local Notation d0 u i j := (d j (mul (G i j) u)).
Local Notation e0 u i j := (d i (d0 u i j)).
Hypothesis symmetric : forall i j, G i j = G j i.
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation Y := (#|J|%:R:R).
Local Notation sub a b := (fun k => a k-b k).
Local Notation cst := (@aer_fit_constant R m).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation L0 := (@aer_fit_density_laplacian R m G).
Variable Z : J -> J -> 'I_m -> coeff.
Local Notation P0 := (@aer_fit_jacobi R m J G D Z).
Variables H K : R.
Hypotheses (db : forall i j, W (t+2) (D i j) H)
  (zb : forall r h i, W t (Z r h i) K).
Local Notation cost A := (M*(M*(B*A))+Y*(M*(K*(M*(B*A))))).
Local Notation drift a r h i := (mul (Z r h i) (flux (a h) i)).


(** Source for [aer_fit_jacobi_rows]: blueprint ce:fit.
    Separate the scalar second order operator from the
    first order coupling. *)
Lemma aer_fit_jacobi_rows a A r :
  S (t+2) a A ->
  P0 a r = (fun k => L0 (a r) k+\sum_h \sum_(i<m) drift a r h i k).
Proof.
move=> ac.
have metric i j : W (`|t|+2) (G i j) B by rewrite ger0_norm //; exact: gb.
have diff i j : W (`|t|+2) (D i j) H by rewrite ger0_norm //; exact: db.
have drift0 u h i : W `|t| (Z u h i) K by rewrite ger0_norm //; exact: zb.
apply: funext=> k.
exact (@aer_fit_moment_operator R m J G Z t a A B H K ac metric diff drift0 r k).
Qed.

(** Source for [aer_fit_jacobi_drift]: blueprint ce:fit.
    Sum the coupling terms with an estimate independent
    of the component. *)
Lemma aer_fit_jacobi_drift a A r x :
  S (t+2) a A ->
  let v k := \sum_h \sum_(i<m) drift a r h i k in
  W t v (Y*(M*(K*(M*(B*A))))) /\
  V v x = \sum_h \sum_(i<m) V (Z r h i) x*V (flux (a h) i) x.
Proof.
move=> ac v.
have low : t <= t+1 by rewrite lerDl ler01.
have fc h i := aer_fit_wiener_order low (le_refl _)
  (aer_fit_flux_bound tp gb i (ac h)).
have term h i := aer_fit_multiply_smooth tp (zb r h i) (fc h i).
have row h : W t (fun k => \sum_(i<m) drift a r h i k) (M*(K*(M*(B*A)))).
  have bd := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
    (fun i => drift a r h i) _ (term h).
  by rewrite card_ord in bd.
split.
- exact (@aer_fit_wiener_uniform_sum R m J t
    (fun h k => \sum_(i<m) drift a r h i k) _ row).
rewrite /v (@aer_fit_uniform_value_sum R m t tp J
  (fun h k => \sum_(i<m) drift a r h i k) _ x row).
apply: eq_bigr=> h _.
rewrite (@aer_fit_uniform_value_sum R m t tp [the finType of 'I_m]
  (fun i => drift a r h i) _ x (term h)).
by apply: eq_bigr=> i _; exact (aer_fit_value_multiply x tp (zb r h i) (fc h i)).
Qed.

(** Source for [aer_fit_jacobi_value]: blueprint ce:fit.
    The two terms are evaluated in the same Fourier order. *)
Theorem aer_fit_jacobi_value a A r x :
  S (t+2) a A ->
  W t (P0 a r) (cost A) /\
  V (P0 a r) x = V (L0 (a r)) x+
    \sum_h \sum_(i<m) V (Z r h i) x*V (flux (a h) i) x.
Proof.
move=> ac; rewrite (aer_fit_jacobi_rows r ac).
have bd := aer_fit_density_bound tp gb (ac r).
have [bc val] := aer_fit_jacobi_drift r x ac.
split; first exact (aer_fit_wiener_add bd bc).
by rewrite (aer_fit_value_add x tp bd bc) val.
Qed.
End FitJacobiValue.
