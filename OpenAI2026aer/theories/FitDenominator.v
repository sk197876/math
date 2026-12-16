(** OpenAI (2026), Lemma 7.1. Division by a nearly constant smooth density *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitAssociative FitCommuting FitPrincipal FitAbsorb.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDenominator.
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


(** Source for [aer_fit_small_inverse]: blueprint ce:fit.
    Invert one plus a small coefficient by iteration in the
    same weighted norm. *)
Theorem aer_fit_small_inverse a A :
  W t a A -> A <= 1/2 ->
  exists r, W t r 2 /\ plus r (mul a r) = cst 1.
Proof.
move=> ac small.
pose T (f : unit -> coeff) (_ : unit) := sub (cst 1) (mul a (f tt)).
have mult : W `|t| a A by rewrite ger0_norm.
have initial : S t (T null) (2/2).
  move=> i; have eqn : T null i = cst 1.
    rewrite /T (@aer_fit_multiply_zero R m t _ _ mult).
    by apply: funext=> k; rewrite subr0.
  have one : N 1 = 1 by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
  rewrite eqn divff ?pnatr_eq0 // -one.
  exact (@aer_fit_constant_bound R m 1 t).
have step f g M : S t f 2 -> S t g 2 -> S t (diff f g) M ->
    S t (diff (T f) (T g)) (M/2).
  move=> fc gc dist i.
  have same : sub (T f i) (T g i) = mul a (sub (g tt) (f tt)).
    rewrite (aer_fit_multiply_subtract mult (gc tt) (fc tt)).
    by apply: funext=> k; rewrite /T; ring.
  have mp := aer_fit_wiener_nonnegative (dist tt).
  have le : A*M <= M/2.
    by move: (ler_wpM2r mp small); rewrite [1/2*M]mulrC div1r.
  rewrite same; apply: (aer_fit_wiener_order (le_refl _) le).
  exact (aer_fit_multiply_bound mult (aer_fit_system_reverse dist tt)).
have [f [fc eqn]] := @aer_fit_fixed_point R m unit t T 2 (ler0n R 2) initial step.
exists (f tt); split; first exact (fc tt).
apply: funext=> k.
have entry : cst 1 k-mul a (f tt) k = f tt k
  := congr1 (fun F => F tt k) eqn.
by rewrite -{1}entry subrK.
Qed.

(** Source for [aer_fit_scalar_inverse]: blueprint ce:fit.
    Restore the constant mode. The bound depends only on
    an upper bound for the reciprocal of the constant. *)
Theorem aer_fit_scalar_inverse a A (c : C) K :
  W t a A -> c != 0 -> N (c^-1) <= K -> K*A <= 1/2 ->
  exists r, W t r (2*K) /\ mul (plus (cst c) a) r = cst 1.
Proof.
move=> ac ne low small.
have ap := aer_fit_wiener_nonnegative ac.
have scaled := aer_fit_wiener_scale (c^-1) ac.
have near := le_trans (ler_wpM2r ap low) small.
have [r [rc eqn]] := aer_fit_small_inverse scaled near.
pose b k := c^-1*r k.
have bc := aer_fit_wiener_scale (c^-1) rc.
have b0 : W `|t| b (N (c^-1)*2) by rewrite ger0_norm.
have r0 : W `|t| r 2 by rewrite ger0_norm.
have a0 : W `|t| a A by rewrite ger0_norm.
have cc := @aer_fit_constant_bound R m c t.
exists b; split.
- apply: (aer_fit_wiener_order (le_refl _) _ bc).
  by rewrite mulrC ler_pM2l.
rewrite (aer_fit_multiply_commute tp (aer_fit_wiener_add cc ac) bc)
  (aer_fit_multiply_add b0 cc ac) (aer_fit_multiply_commute tp bc cc)
  aer_fit_multiply_constant (aer_fit_multiply_commute tp bc ac).
rewrite (aer_fit_multiply_commute tp scaled rc)
  (aer_fit_multiply_scale _ r0 ac) (aer_fit_multiply_commute tp rc ac) in eqn.
rewrite /b (aer_fit_multiply_scale _ a0 rc).
have fix0 : (fun k => c*(c^-1*r k)+c^-1*mul a r k) =
    (fun k => r k+c^-1*mul a r k).
  by apply: funext=> k; rewrite mulrA mulfV // mul1r.
by rewrite fix0.
Qed.
End FitDenominator.
