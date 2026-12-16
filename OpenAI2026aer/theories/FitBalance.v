(** OpenAI (2026), Lemma 7.1. The first order equations for the projected flux *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitBalance.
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
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation E := (@aer_fit_equal R m).
Local Notation S := (@aer_fit_system R m J).
Local Notation M := (m%:R : R).
Local Notation Y := (#|J|%:R : R).
Variable Z : drift.


(** Source for [aer_fit_balance]: blueprint ce:fit.
    Take the divergence of a flux and add the contraction
    against the drift. *)
Definition aer_fit_balance (u : flow) (r : J) (k : L) :=
  (\sum_(i<m) d i (u r i) k)+
  (\sum_h \sum_(i<m) mul (Z r h i) (u h i) k).
Local Notation P := aer_fit_balance.

Variables (t : int) (K : R).
Hypothesis smooth : forall r h i, W `|t| (Z r h i) K.
Local Notation bd u A := (forall h i, W (t+1) (u h i) A).
Local Notation cost A := (M*A+Y*(M*(K*A))).

(** Source for [aer_fit_balance_bound]: blueprint ce:fit.
    Both terms have the same negative order after discarding
    one derivative in the drift term. *)
Lemma aer_fit_balance_bound u A :
  bd u A -> S t (P u) (cost A).
Proof.
move=> uc r.
have low : t <= t+1 by rewrite lerDl ler01.
have term h i := aer_fit_multiply_bound (smooth r h i)
  (aer_fit_wiener_order low (le_refl _) (uc h i)).
have first := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun i => d i (u r i)) A (fun i => aer_fit_differentiation_bound i (uc r i)).
have second h := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun i => mul (Z r h i) (u h i)) (K*A) (term h).
have thick := @aer_fit_wiener_uniform_sum R m J t
  (fun h k => \sum_(i<m) mul (Z r h i) (u h i) k) (#|'I_m|%:R*(K*A)) second.
rewrite !card_ord in first thick; exact (aer_fit_wiener_add first thick).
Qed.

(** Source for [aer_fit_balance_add]: blueprint ce:fit.
    The equation is additive on fluxes of finite order. *)
Lemma aer_fit_balance_add u v A B :
  bd u A -> bd v B ->
  P (fun h i => add (u h i) (v h i)) = (fun r => add (P u r) (P v r)).
Proof.
move=> uc vc; apply: funext=> r; apply: funext=> k.
have low : t <= t+1 by rewrite lerDl ler01.
have term h i := aer_fit_multiply_add (smooth r h i)
  (aer_fit_wiener_order low (le_refl _) (uc h i))
  (aer_fit_wiener_order low (le_refl _) (vc h i)).
rewrite /P [in RHS]addrACA; congr (_+_).
- by rewrite -big_split /=; apply: eq_bigr=> i _; rewrite aer_fit_differentiate_add.
rewrite -big_split /=; apply: eq_bigr=> h _.
by rewrite -big_split /=; apply: eq_bigr=> i _; rewrite term.
Qed.

(** Source for [aer_fit_balance_equal]: blueprint ce:fit.
    A local identity of fluxes gives the identity of their
    divergences with the squared cut-off. *)
Lemma aer_fit_balance_equal z (u v : flow) :
  F0 (`|t|+1) z -> (forall h i, E (t+1) z (u h i) (v h i)) ->
  forall r, E t (sq z) (P u r) (P v r).
Proof.
move=> [C0 zc] each r.
have down : `|t| <= `|t|+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order down (le_refl _) zc.
have z2 : F0 `|t| (sq z).
  exists (C0*C0); exact (aer_fit_multiply_smooth (normr_ge0 _) z0 z0).
have first := @aer_fit_equal_sum R m [the finType of 'I_m] t (sq z)
  (fun i => d i (u r i)) (fun i => d i (v r i)) z2
  (fun i => aer_fit_equal_derivative i (ex_intro _ _ zc) (each r i)).
have low : t <= t+1 by rewrite lerDl ler01.
have term h i : E t (sq z) (mul (Z r h i) (u h i)) (mul (Z r h i) (v h i)).
  apply: (aer_fit_equal_multiply z2 (ex_intro _ _ (smooth r h i))).
  exact (aer_fit_equal_square (ex_intro _ _ z0) (aer_fit_equal_order low (each h i))).
have second h := @aer_fit_equal_sum R m [the finType of 'I_m] t (sq z)
  (fun i => mul (Z r h i) (u h i)) (fun i => mul (Z r h i) (v h i)) z2 (term h).
have thick := @aer_fit_equal_sum R m J t (sq z)
  (fun h k => \sum_(i<m) mul (Z r h i) (u h i) k)
  (fun h k => \sum_(i<m) mul (Z r h i) (v h i) k) z2 second.
exact (aer_fit_equal_add z2 first thick).
Qed.

(** Source for [aer_fit_balance_error]: blueprint ce:fit.
    A small discrepancy in the flux contributes its divergence
    and a lower order term to the error. *)
Theorem aer_fit_balance_error z (f u v : flow) (g : field) A B D :
  F0 (`|t|+1) z -> bd u A -> bd v B -> S t g D ->
  (forall h i, E (t+1) z (f h i) (add (u h i) (v h i))) ->
  (forall r, E t z (P u r) (g r)) ->
  exists h, S t h (D+cost B) /\ forall r, E t (sq z) (P f r) (h r).
Proof.
move=> zc uc vc gc local balance.
have pay := aer_fit_balance_bound vc.
exists (fun r => add (g r) (P v r)); split.
- move=> r; exact (aer_fit_wiener_add (gc r) (pay r)).
move=> r.
have first := aer_fit_balance_equal zc local r.
rewrite (aer_fit_balance_add uc vc) in first.
have [C0 smooth0] := zc.
have down : `|t| <= `|t|+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order down (le_refl _) smooth0.
have z2 : F0 `|t| (sq z).
  exists (C0*C0); exact (aer_fit_multiply_smooth (normr_ge0 _) z0 z0).
apply: (aer_fit_equal_trans first).
apply: (aer_fit_equal_add z2 (aer_fit_equal_square (ex_intro _ _ z0) (balance r))).
exact (aer_fit_equal_refl _ (ex_intro _ _ (pay r))).
Qed.
End FitBalance.
