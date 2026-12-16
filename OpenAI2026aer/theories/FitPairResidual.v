(** OpenAI (2026), Lemma 7.1. Dividing the first moment by the density *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative FitProductValues FitMomentOperator FitFluxValues FitDensityRule
  FitIteration FitResolvent FitJacobi FitJacobiValue FitJacobiProduct FitFluxPair FitRecovery.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitEquationLocal FitFluxRemainder FitAbsorb.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairResidual.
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
Local Notation B := (2:R).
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
Variable eps : R.
Hypothesis ep : 0 <= eps.
Local Notation H := eps.
Local Notation K := eps.
Hypotheses (db : forall i j, W (t+2) (D i j) H)
  (zb : forall r h i, W t (Z r h i) K).
Local Notation cost A := (M*(M*(B*A))+Y*(M*(K*(M*(B*A))))).
Local Notation drift a r h i := (mul (Z r h i) (flux (a h) i)).
Local Notation times a b := (fun j => mul a (b j)).

Local Notation cube := (@aer_fit_cube R m).
Local Notation term := (@aer_fit_displacement_value R m G J Z).
Variables (a z e w0 : coeff) (b : field) (A D0 Z0 D1 B0 : R).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation sq b := (mul b b).
Local Notation fourth b := (sq (sq b)).
Hypotheses (ac : W (t+2) a A) (bc : S (t+2) b D0) (zc : W (t+2) z Z0)
  (ec : W (t+2) e D1) (wc : W (t+2) w0 B0)
  (inverse : mul z (mul a e) = z) (inside : mul z w0 = z)
  (density : mul (fourth w0) (L0 a) = zero)
  (moment : forall r, mul (fourth w0) (P0 b r) = zero).
Local Notation v := (times e b).
Local Notation f := (fun i => mul (sq z) (flux a i)).
Local Notation bill := (D1*D0+D1*D0+Y*(eps*(D1*D0))).
Local Notation ij := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((ij * (bool*bool)) + ((J * ij) * bool))%type]).
Local Notation source := (@aer_fit_jacobi_source m J).
Local Notation p := (@aer_fit_jacobi_first m J).
Local Notation q := (@aer_fit_jacobi_second m J).
Local Notation c := (@aer_fit_jacobi_coefficient R m J G D Z).


(** Source for [aer_fit_quotient_equation]: blueprint eq:ce:moment.
    The local quotient times the density is the smoothed
    first moment on the support of the inner test. Both
    equations there are homogeneous. *)
Lemma aer_fit_quotient_equation x :
  V (sq z) x != 0 ->
  [ /\ V e x*V a x = 1, V (L0 a) x = 0 &
    forall r, V (P0 (times a v) r) x = 0 ].
Proof.
have pos : 0 <= t+2 := addr_ge0 tp (ler0n _ 2).
have low : t <= t+2 by rewrite lerDl.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have w1 := aer_fit_wiener_order low (le_refl _) wc.
rewrite (aer_fit_value_multiply x pos zc zc) mulf_eq0 orbb=> nz.
have wz : V w0 x != 0 by rewrite (aer_fit_cut_value pos zc wc inside nz) oner_neq0.
have ae := aer_fit_multiply_smooth pos ac ec.
split.
- have same := aer_fit_cut_value pos zc ae inverse nz.
  by rewrite mulrC; rewrite (aer_fit_value_multiply x pos ac ec) in same.
- exact (aer_fit_fourth_value tp w1 (aer_fit_density_bound tp gb ac) density wz).
move=> r.
have le : t+1 <= t+2 by rewrite lerD2l.
have g1 i j := aer_fit_wiener_order le (le_refl _) (gb i j).
have full := @aer_fit_jacobi_bound R m J G D Z t eps tp ep g1 db zb.
have vc h := aer_fit_multiply_smooth pos ec (bc h).
have av h := aer_fit_multiply_smooth pos ac (vc h).
have hit h : mul z (times a v h) = mul z (b h).
  have a0 : W `|t+2| a A by rewrite ger0_norm.
  have e0 : W `|t+2| e D1 by rewrite ger0_norm.
  have z1 : W `|t+2| z Z0 by rewrite ger0_norm.
  have ae0 : W `|t+2| (mul a e) (A*D1) by rewrite ger0_norm.
  have same : times a v h = mul (mul a e) (b h).
    by apply: funext=> k; rewrite (aer_fit_multiply_associative a0 e0 (bc h)).
  by rewrite same (aer_fit_absorb z1 ae0 inverse (bc h)).
have eqn := @aer_fit_equation_local R m J labels source p q c t (2*eps) tp
  z (times a v) b Z0 _ D0 (mulr_ge0 (ler0n R 2) ep) full zc av bc hit r x nz.
have bd := (@aer_fit_jacobi_value R m t tp G 2 gb J Z eps eps db zb b D0 r x bc).1.
exact (eq_trans eqn (aer_fit_fourth_value tp w1 bd (moment r) wz)).
Qed.

(** Source for [aer_fit_quotient_residual]: blueprint eq:ce:moment.
    In the equation for the quotient, the only error is a
    product of its size and the weak size of the flux. *)
Theorem aer_fit_quotient_residual s (g : field) Q0 U :
  `|s| <= t -> S t g Q0 ->
  (forall r x, cube x -> V (g r) x = term v r x) ->
  (forall i, W s (f i) U) ->
  S s (times (sq z) g) (D1*(M*(bill*U))).
Proof.
move=> le gc trace weak.
have pos : 0 <= t+2 := addr_ge0 tp (ler0n _ 2).
have low : t <= t+2 by rewrite lerDl.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have e0 := aer_fit_wiener_order low (le_refl _) ec.
have vc h := aer_fit_multiply_smooth pos ec (bc h).
exact (@aer_fit_flux_remainder R m t tp G 2 gb symmetric J Z eps eps db zb
  a (sq z) e v A (D1*D0) (Z0*Z0) D1 ac vc (aer_fit_multiply_smooth tp z0 z0)
  e0 s g Q0 U le gc trace (fun x _ => @aer_fit_quotient_equation x) weak).
Qed.
End FitPairResidual.
