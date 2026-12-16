(** OpenAI (2026), Lemma 7.1. A lower bound for the approximate density *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitAssociative FitCommuting FitPrincipal FitAbsorb FitDenominator FitLocalDivision.
From Federer Require Import ComplexModulusInverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDensityAnchor.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation cst := (@aer_fit_constant R m).
Local Notation S t := (@aer_fit_system R m unit t).
Local Notation sub a b := (fun k => a k-b k).
Local Notation diff a b := (fun j => sub (a j) (b j)).
Local Notation plus a b := (fun k => a k+b k).
Local Notation null := (fun _ : unit => zero).
Variable t : int.
Hypothesis tp : 0 <= t.
Variables (s : int) (a u v z : coeff) (c : C) (A U B Z D0 eps L0 : R).
Hypotheses (ac : W t a A) (vc : W t v B) (zc : W t z Z)
  (z0 : W `|s| z Z) (ua : W s a A) (uc : W s u U)
  (zp : 0 < Z) (lp : 0 < L0) (inside : mul z v = z)
  (low : L0 <= N (mul z u 0))
  (close : W s (mul z (sub u a)) D0)
  (flat : W t (mul v (sub a (cst c))) eps)
  (small : D0+Z*eps <= L0/2).


(** Source for [aer_fit_average_size]: blueprint ce:fit.
    The weight at zero frequency is one in every order. *)
Lemma aer_fit_average_size q b M : W q b M -> N (b 0) <= M.
Proof.
move=> bd; by have := aer_fit_wiener_coefficient 0 bd; rewrite aer_fit_weight_constant divr1.
Qed.

(** Source for [aer_fit_density_anchor]: blueprint ce:fit.
    A single positive local mass test controls the denominator.
    The two errors are the weak discrepancy with the true
    projected mass and the oscillation of its smooth replacement. *)
Theorem aer_fit_density_anchor : c != 0 /\ N (c^-1) <= 2*Z/L0.
Proof.
have near := aer_fit_average_size close.
rewrite (aer_fit_multiply_subtract z0 uc ua) in near.
have test := aer_fit_average_size (aer_fit_multiply_smooth tp zc flat).
have cc := @aer_fit_constant_bound R m c t.
have z1 : W `|t| z Z by rewrite ger0_norm.
have v1 : W `|t| v B by rewrite ger0_norm.
rewrite (aer_fit_absorb z1 v1 inside (aer_fit_wiener_subtract ac cc))
  (aer_fit_multiply_subtract z1 ac cc)
  (aer_fit_multiply_commute tp zc cc) aer_fit_multiply_constant in test.
have tri := real_seminorm_triangle gn.1 (mul z u 0-mul z a 0) (mul z a 0-c*z 0).
rewrite addrA subrK in tri.
have first := le_trans (le_trans tri (lerD near test)) small.
have tail := real_seminorm_triangle gn.1 (mul z u 0-c*z 0) (c*z 0).
rewrite subrK [N (c*z 0)]complex_modulus_mul in tail.
have last := ler_wpM2l (complex_modulus_ge0 c) (aer_fit_average_size zc).
have total := le_trans low (le_trans tail (lerD first last)).
have less : L0/2 <= N c*Z.
  by lra.
have pos : 0 < N c.
  have hi := lt_le_trans (divr_gt0 lp (ltr0n R 2)) less.
  by rewrite -[0](@mul0r _ Z) (ltr_pM2r zp) in hi.
have ne : c != 0.
  case: (eqVneq c 0)=> [eqn|//].
  by rewrite eqn (real_seminorm_zero gn.1) ltxx in pos.
split=> //; rewrite complex_modulus_inverse ler_pdivlMr //.
rewrite mulrC ler_pdivrMr //.
have same : 2*Z*N c = N c*Z*2 by ring.
by rewrite same -ler_pdivrMr.
Qed.

(** Source for [aer_fit_density_division]: blueprint ce:fit.
    The reciprocal is bounded independently of the precise
    value of the smooth density at the centre. *)
Theorem aer_fit_density_division :
  2*Z/L0*eps <= 1/2 ->
  exists r, W t r (2*(2*Z/L0)) /\
    forall w H, W t w H -> mul w v = w -> mul w (mul a r) = w.
Proof.
move=> gap; have [ne upper] := aer_fit_density_anchor.
exact (aer_fit_local_reciprocal tp ac vc ne upper gap flat).
Qed.
End FitDensityAnchor.
