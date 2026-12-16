(** OpenAI (2026), Lemma 7.1. A reciprocal on the interior of a patch *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitAssociative FitCommuting FitPrincipal FitAbsorb FitDenominator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLocalDivision.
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
Variables (a v : coeff) (c : C) (A B K eps : R).
Hypotheses (ac : W t a A) (vc : W t v B)
  (ne : c != 0) (low : N (c^-1) <= K) (small : K*eps <= 1/2)
  (local : W t (mul v (sub a (cst c))) eps).


(** Source for [aer_fit_local_reciprocal]: blueprint ce:fit.
    Extend the density by a constant outside the working
    region before taking its reciprocal. The inverse then
    works on every smaller patch. *)
Theorem aer_fit_local_reciprocal :
  exists r, W t r (2*K) /\
    forall z Z, W t z Z -> mul z v = z -> mul z (mul a r) = z.
Proof.
have [r [rc eqn]] := aer_fit_scalar_inverse tp local ne low small.
have cc := @aer_fit_constant_bound R m c t.
have plus0 := aer_fit_wiener_add cc local.
have diff := aer_fit_wiener_subtract ac cc.
have v0 : W `|t| v B by rewrite ger0_norm.
have r0 : W `|t| r (2*K) by rewrite ger0_norm.
have c0 : W `|t| (cst c) (N c) by rewrite ger0_norm.
have a0 : W `|t| a A by rewrite ger0_norm.
have full : W `|t| (plus (cst c) (mul v (sub a (cst c)))) (N c+eps)
  by rewrite ger0_norm.
exists r; split=> // z Z zc hit.
have z0 : W `|t| z Z by rewrite ger0_norm.
have same : mul z (plus (cst c) (mul v (sub a (cst c)))) = mul z a.
  rewrite (aer_fit_multiply_add z0 cc local)
    (aer_fit_absorb z0 v0 hit diff) (aer_fit_multiply_subtract z0 ac cc).
  by apply: funext=> k; rewrite addrC subrK.
have one := @aer_fit_constant_bound R m 1 t.
have idem : mul z (cst 1) = z.
  rewrite (aer_fit_multiply_commute tp zc one) aer_fit_multiply_constant.
  by apply: funext=> k; rewrite mul1r.
apply: funext=> k.
have exact0 := congr1 (fun f => mul z f k) eqn.
by rewrite (aer_fit_multiply_associative z0 full rc) same
  -(aer_fit_multiply_associative z0 a0 rc) idem in exact0.
Qed.

(** Source for [aer_fit_local_division]: blueprint ce:fit.
    Divide every component of the smooth height moment
    by the same smooth approximation to the projected mass. *)
Theorem aer_fit_local_division (J : Type) (h : J -> coeff) H :
  (forall j, W t (h j) H) ->
  exists f : J -> coeff, (forall j, W t (f j) (2*K*H)) /\
    forall z Z, W t z Z -> mul z v = z ->
      forall j, mul z (mul a (f j)) = mul z (h j).
Proof.
move=> hc; have [r [rc exact0]] := aer_fit_local_reciprocal.
exists (fun j => mul r (h j)); split.
- move=> j; exact (aer_fit_multiply_smooth tp rc (hc j)).
move=> z Z zc hit j.
have z0 : W `|t| z Z by rewrite ger0_norm.
have a0 : W `|t| a A by rewrite ger0_norm.
have r0 : W `|t| r (2*K) by rewrite ger0_norm.
have ar : W `|t| (mul a r) (A*(2*K)) by rewrite ger0_norm //; exact: aer_fit_multiply_smooth.
have eqn : mul a (mul r (h j)) = mul (mul a r) (h j).
  by apply: funext=> k; rewrite (aer_fit_multiply_associative a0 r0 (hc j)).
rewrite eqn; apply: funext=> k.
by rewrite (aer_fit_multiply_associative z0 ar (hc j)) (exact0 _ _ zc hit).
Qed.
End FitLocalDivision.
