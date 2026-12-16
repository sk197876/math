(** OpenAI (2026), Lemma 7.1. Small oscillation of the projected density *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitMomentOperator FitResolvent FitPrincipal FitMatrix FitSmallFlux.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSmallGradient.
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
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).
Local Notation E := (@aer_fit_equal R m).
Local Notation M := (m%:R : R).
Local Notation base := ('I_m -> 'I_m -> coeff).
Variables (t : int) (a u z w : coeff) (G H : base).
Local Notation Id := (@aer_fit_matrix_unit R m m).
Local Notation flux := (@aer_fit_moment_flux R m Id).
Local Notation div i k := (\sum_(j<m) d j (H i j) k).
Local Notation error0 := (mul w (sub u a)).
Local Notation bad i j := (sub (mul (G i j) u) (H i j)).
Local Notation err i j := (sub (bad i j) (mul (G i j) error0)).
Variables A B U Z K L0 : R.
Hypotheses (ac : W (t+1) a A) (uc : W (t+1) u U)
  (gc : forall i j, W `|t+1| (G i j) B)
  (zc : W (`|t|+1) z Z) (wc : W `|t+1| w K)
  (inside : mul z w = z)
  (small : W (t+1) error0 L0).


(** Source for [aer_fit_identity_flux]: blueprint ce:fit.
    The flux of the identity is the gradient. *)
Lemma aer_fit_identity_flux i : flux a i = d i a.
Proof.
apply: funext=> k; rewrite /flux (bigD1 i) //= /Id aer_fit_multiply_constant eqxx /=.
rewrite aer_fit_differentiate_scale mul1r addrC big1 ?add0r //.
move=> j neq; rewrite aer_fit_multiply_constant aer_fit_differentiate_scale.
by rewrite eq_sym (negPf neq) mul0r.
Qed.

(** Source for [aer_fit_small_gradient]: blueprint ce:fit.
    Replace the graph metric by the identity when estimating
    the oscillation alone. The discrepancy at this stage may
    contain the full squared slope of the graph. *)
Theorem aer_fit_small_gradient P0 Q0 :
  (forall i j, W (t+1) (bad i j) P0) ->
  (forall i j, W `|t+1| (sub (G i j) (Id i j)) Q0) ->
  (forall i, E t z (fun k => div i k) zero) ->
  forall i, W t (mul (sq z) (d i a)) (Z*Z*(M*(P0+Q0*U+L0))).
Proof.
move=> gap delta station i.
have ic := @aer_fit_matrix_unit_bound R m `|t+1| m.
have close h j : W (t+1) (sub (mul (Id h j) u) (H h j)) (P0+Q0*U).
  have bd := aer_fit_wiener_subtract (gap h j) (aer_fit_multiply_bound (delta h j) uc).
  rewrite (aer_fit_coefficient_subtract (gc h j) (ic h j) uc) in bd.
  have same : sub (bad h j) (sub (mul (G h j) u) (mul (Id h j) u)) =
      sub (mul (Id h j) u) (H h j) by apply: funext=> k; ring.
  by rewrite same in bd.
rewrite -aer_fit_identity_flux.
have bound := @aer_fit_smoothed_flux R m t a u z w Id H A 1 U Z K L0
  ac uc ic zc wc inside small (P0+Q0*U) close station i.
by rewrite mul1r in bound.
Qed.
End FitSmallGradient.
