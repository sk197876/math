(** OpenAI (2026), Lemma 7.1. Inversion of an absolutely convergent Fourier series *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology set_interval normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactInterval ContactPrimitive
  FitPhase FitCurve FitContinuous FitIntegral FitOrthogonality FitFejer FitFejerIntegral.
From Federer Require Import CurveArcLength StieltjesIntegral StieltjesMonotone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.
From OpenAI2026aer Require Import FitFejerUniqueness FitSumUP FitSumExistence FitSum FitSynthesis.

Section FitInverse.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation c := (@aer_fit_complex R).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation dc := (@aer_fit_derivative R).
Local Notation sc f := (continuous (f : line -> line)).
Local Notation len := (pi+pi).
Local Notation up := (pi+len).
Local Notation J := (@aer_fit_integral R pi up).
Local Notation pp := (real_trigonometry_pi_positive basic).
Local Notation F := (@aer_fit_fejer R).
Local Notation ab := (@aer_fit_period_order R).
Local Notation CR := (restricted_space emb C^o).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation series a := (@aer_fit_synthesis R _ R a mode).

(** Source for [aer_fit_harmonic_moment]: blueprint eq:ce:inverse.
    Pair with the frequency of opposite sign. *)
Definition aer_fit_harmonic_moment (f : R -> C) (k : int) :=
  J (fun x => f x*mode (-k) x).
Local Notation H := aer_fit_harmonic_moment.

(** Source for [aer_fit_harmonic_coefficient]: blueprint eq:ce:inverse.
    Divide the moment by the length of the period. *)
Definition aer_fit_harmonic_coefficient (f : R -> C) (k : int) :=
  (emb len)^-1*H f k.
Local Notation coeff := aer_fit_harmonic_coefficient.

(** Source for [aer_fit_harmonic_scale]: blueprint eq:ce:inverse.
    The period is nonzero. *)
Lemma aer_fit_harmonic_scale f k : coeff f k*emb len = H f k.
Proof.
have pos := addr_gt0 pp pp.
have nz : emb len != 0 by rewrite fmorph_eq0 lt0r_neq0.
by rewrite /coeff mulrC mulrA mulfV ?mul1r.
Qed.

Variable a : int -> C.
Local Notation S0 A := (fun x => \sum_(i <- A) a i*mode i x).

(** Source for [aer_fit_harmonic_partial]: blueprint eq:ce:inverse.
    The finite polynomial is continuous. *)
Lemma aer_fit_harmonic_partial (A : {fset int}) : ct (S0 A).
Proof.
apply: aer_fit_continuous_finite=> i _.
exact (aer_fit_continuous_product (@aer_fit_continuous_constant R _)
  (@aer_fit_phase_continuous R _)).
Qed.

(** Source for [aer_fit_harmonic_polynomial]: blueprint eq:ce:inverse.
    Orthogonality recovers each coefficient of the finite polynomial. *)
Lemma aer_fit_harmonic_polynomial (A : {fset int}) k :
  k \in A -> H (S0 A) k = a k*emb len.
Proof.
move=> ak.
pose g (i : int) := fun x => a i*mode (i-k) x.
have cg i (_ : i \in A) : ct (g i) :=
  aer_fit_continuous_product (@aer_fit_continuous_constant R _)
    (@aer_fit_phase_continuous R _).
have same : (fun x => (\sum_(i <- A) a i*mode i x)*mode (-k) x) =
    (fun x => \sum_(i <- A) g i x).
  apply: funext=> x; rewrite mulr_suml; apply: eq_bigr=> i _.
  by rewrite /g /= intrD mulrDl aer_fit_phase_add mulrA.
have eqn i : J (g i) = if i == k then a i*emb len else 0.
  rewrite /g (aer_fit_integral_scale ab _ (@aer_fit_phase_continuous R _))
    aer_fit_orthogonality subr_eq0.
  by case: ifP=> // _; rewrite mulr0.
rewrite /H same (aer_fit_integral_finite cg) (big_fsetD1 _ ak) eqn eqxx.
rewrite /= [X in _+X]big1_fset ?addr0 //.
by move=> i; rewrite !inE=> /andP[ne _] _; rewrite eqn (negbTE ne).
Qed.

Variable M : R.
Hypothesis bd : abs a M.
Local Lemma modulus (i : int) (x : R) : N (mode i x) = 1.
Proof. exact: aer_fit_phase_modulus. Qed.

(** Source for [aer_fit_harmonic_continuous]: blueprint eq:ce:inverse.
    Pass continuity to the uniform limit. *)
Lemma aer_fit_harmonic_continuous : ct (series a).
Proof.
apply: aer_fit_complex_limit=> e ep.
have [A hit] := @aer_fit_synthesis_limit R _ R a mode M
  modulus bd e ep.
exists (S0 A); split; first exact (aer_fit_harmonic_partial A).
exact (hit A (fsubset_refl _)).
Qed.

(** Source for [aer_fit_harmonic_series]: blueprint eq:ce:inverse.
    Every sufficiently large polynomial has the prescribed moment.
    Uniform convergence controls the error in the integral. *)
Theorem aer_fit_harmonic_series k : H (series a) k = a k*emb len.
Proof.
pose value := H (series a) k-a k*emb len.
suff vz : value = 0 by exact (subr0_eq vz).
apply/eqP; rewrite -complex_modulus_eq0.
apply/eqP; apply: le_anti; apply/andP; split; last exact: complex_modulus_ge0.
case: (lerP (N value) 0)=> [//|pos].
have lp := addr_gt0 pp pp.
pose e := N value/(4*len).
have ep : 0 < e by rewrite /e divr_gt0 ?mulr_gt0 ?ltr0n.
have [A hit] := @aer_fit_synthesis_limit R _ R a mode M
  modulus bd e ep.
pose B := k |` A.
have eqn := aer_fit_harmonic_polynomial (fset1U1 k A).
have bound := hit B (fsubsetU1 k A).
have cf := aer_fit_continuous_product aer_fit_harmonic_continuous
  (@aer_fit_phase_continuous R ((-k)%:~R:R)).
have cg := aer_fit_continuous_product (aer_fit_harmonic_partial B)
  (@aer_fit_phase_continuous R ((-k)%:~R:R)).
have cont := aer_fit_continuous_difference cf cg.
have upper x (_ : pi <= x <= up) :
    N (series a x*mode (-k) x-S0 B x*mode (-k) x) <= e.
  by rewrite -mulrBl complex_modulus_mul aer_fit_phase_modulus mulr1; exact (ltW (bound x)).
have le := aer_fit_integral_bound ab cont (ltW ep) upper.
have interval : up-pi = len by rewrite [up]addrC addrK.
rewrite (aer_fit_integral_difference ab cf cg) interval in le.
have small : N value <= 2*(len*e) by rewrite /value -eqn; exact le.
have first : e*(4*len) = N value.
  by rewrite /e divfK ?lt0r_neq0 ?mulr_gt0 ?ltr0n.
have id : e*(4*len) = 2*(2*(len*e)) by ring.
by lra.
Qed.
End FitInverse.

Section FitInversion.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation len := (pi+pi).
Local Notation up := (pi+len).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation CR := (restricted_space emb C^o).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation series a := (@aer_fit_synthesis R _ R a mode).
Local Notation coeff := (@aer_fit_harmonic_coefficient R).

(** Source for [aer_fit_fourier_inversion]: blueprint eq:ce:inverse.
    Subtract the sum of the series. All moments of the difference
    vanish, so the scalar kernel argument identifies the function
    at every interior point of the period. *)
Theorem aer_fit_fourier_inversion f B M :
  ct f -> (forall x, pi <= x <= up -> N (f x) <= B) ->
  abs (coeff f) M ->
  forall x, pi < x < up -> series (coeff f) x = f x.
Proof.
move=> cf bound bd x interior.
pose g := series (coeff f).
have cg : ct g := aer_fit_harmonic_continuous bd.
have modulus (i : int) (t : R) : N (mode i t) = 1 := aer_fit_phase_modulus _.
have cap t (hit : pi <= t <= up) : N (g t-f t) <= M+B.
  apply: le_trans (real_seminorm_triangle gn.1 _ _) _.
  rewrite (real_seminorm_negate gn.1).
  exact (lerD (@aer_fit_synthesis_bound R _ R (coeff f)
    mode M modulus bd t) (bound _ hit)).
apply: subr0_eq.
apply: (@aer_fit_fourier_unique R _ x (M+B)
  (aer_fit_continuous_difference cg cf) cap _ interior)=> k.
have ck := @aer_fit_phase_continuous R (k%:~R:R).
have same : (fun t => (g t-f t)*mode k t) =
    (fun t => g t*mode k t-f t*mode k t)
  by apply: funext=> t; rewrite mulrBl.
rewrite same (aer_fit_integral_difference (@aer_fit_period_order R)
  (aer_fit_continuous_product cg ck) (aer_fit_continuous_product cf ck)).
have eqn := @aer_fit_harmonic_series R (coeff f) M bd (-k).
rewrite aer_fit_harmonic_scale /aer_fit_harmonic_moment opprK in eqn.
by rewrite /g eqn subrr.
Qed.
End FitInversion.
