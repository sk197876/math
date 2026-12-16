(** OpenAI (2026), Lemma 7.1. Smooth replacement of the projected moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitMomentTensor
  FitJacobi FitJacobiExpansion FitMomentOperator FitResolvent FitEllipticMap FitSystemInterior
  FitRows FitBootstrap FitHomogeneous FitApproximation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProjected.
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

Local Notation tensor := (J -> 'I_m -> 'I_m -> coeff).
Local Notation plust a b := (fun r i j => add (a r i j) (b r i j)).
Local Notation plusf a b := (fun r i => add (a r i) (b r i)).

Local Notation pair := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((pair * (bool*bool)) + ((J * pair) * bool))%type]).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation cst := (@aer_fit_constant R m).
Variables (G : base) (Z : drift).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation source := (@aer_fit_jacobi_source m J).
Local Notation first := (@aer_fit_jacobi_first m J).
Local Notation second := (@aer_fit_jacobi_second m J).
Local Notation c := (@aer_fit_jacobi_coefficient R m J G D Z).
Local Notation P := (@aer_fit_balance R m J Z).
Local Notation op0 := (@aer_fit_jacobi R m J G D Z).
Local Notation div0 := (@aer_fit_tensor_flux R m J).
Variables (t T : int) (eps : R).
Local Notation s := (t+2).
Hypotheses (bottom : `|s|+2 <= T) (ep : 0 <= eps)
  (gb : forall i j, W (T+2) (G i j) 2)
  (db : forall i j, W (T+2) (D i j) eps)
  (zb : forall r h i, W T (Z r h i) eps).
Local Notation cost A := (M*(M*A)+Y*(M*(eps*(M*A)))).


(** Source for [aer_fit_projected_low]: blueprint ce:fit.
    The lowest multiplier order is sufficient for the two
    derivatives falling on the projected data. *)
Lemma aer_fit_projected_low : `|t| <= T.
Proof.
have le := ler_normD s (-2).
rewrite addrK normrN [ `|2:int|]ger0_norm // in le.
exact (le_trans le bottom).
Qed.

(** Source for [aer_fit_projected_error]: blueprint ce:fit.
    The first order equations imply an elliptic equation
    with a controlled error after squaring the cut-off. *)
Lemma aer_fit_projected_error z (a : field) (H : tensor) (u : flow) (g : field)
    A U B L0 :
  F0 (`|t|+1) z -> S s a A -> (forall r i, W (t+1) (u r i) U) ->
  (forall r i j, W s (sub (mul (G i j) (a r)) (H r i j)) B) ->
  S t g L0 -> (forall r i, E (t+1) z (div0 H r i) (u r i)) ->
  (forall r, E t z (P u r) (g r)) ->
  exists h, S t h (L0+cost B) /\ forall r, mul (sq z) (op0 a r) = mul (sq z) (h r).
Proof.
move=> zc ac uc delta gc one two.
have low := aer_fit_projected_low.
have smooth r h i := aer_fit_wiener_order low (le_refl _) (zb r h i).
have hi : `|t|+2 <= T+2 by rewrite lerD2r.
have bg i j := aer_fit_wiener_order hi (le_refl _) (gb i j).
have bd i j := aer_fit_wiener_order hi (le_refl _) (db i j).
pose F1 : tensor := fun r i j => mul (G i j) (a r).
have [h [cap local]] := @aer_fit_tensor_error R m J t Z eps smooth z
  F1 H u g U B L0 zc uc delta gc one two.
exists h; split=> // r.
have same : op0 a r = P (div0 F1) r.
  apply: funext=> k.
  exact (@aer_fit_moment_operator R m J G Z t a A 2 eps eps ac bg bd smooth r k).
by rewrite same; have [_ _ eqn] := local r.
Qed.

Variables (b z : coeff) (B0 C0 : R) (n : nat).
Local Notation H0 := ((1+m%:R)^+2*(1+B0)+1).
Local Notation auxiliary := (`|s|+n%:Z+4).
Local Notation restrict := (@aer_fit_cut_system R m J).
Local Notation budget := (@aer_fit_interior_budget R m labels B0 (2*eps) (C0*C0)).
Local Notation gain := (@aer_fit_interior_cost R budget n).
Hypotheses (top : s+n%:Z-2 <= T)
  (unit : b 0 = 1) (bb : W T b B0) (zc : W auxiliary z C0)
  (small : H0*(#|labels|%:R*(2*eps)) <= 1/2)
  (off : mul (sq z) b = zero).

(** Source for [aer_fit_projected]: blueprint ce:fit.
    The smooth field solves the homogeneous equation in every
    smaller patch. Its weak distance to the original moment
    is bounded by the two errors in the stationary equations. *)
Theorem aer_fit_projected (a : field) (H : tensor) (u : flow) (g : field)
    A U B L0 :
  0 <= A -> 0 <= B -> 0 <= L0 ->
  S s a A -> (forall r i, W (t+1) (u r i) U) ->
  (forall r i j, W s (sub (mul (G i j) (a r)) (H r i j)) B) ->
  S t g L0 -> (forall r i, E (t+1) z (div0 H r i) (u r i)) ->
  (forall r, E t z (P u r) (g r)) ->
  exists v, [ /\ 0 <= gain.1, S (s+n%:Z) v (gain.1*(A+2*(H0*(L0+cost B)))) &
    forall w C1, W auxiliary w C1 -> mul w (sq z) = w ->
      S s (restrict w (fun r => sub (a r) (v r))) (C1*(2*(H0*(L0+cost B)))) /\
      forall r, mul (sq (sq w)) (op0 v r) = zero ].
Proof.
move=> ap bp lp ac uc delta gc one two.
have tp := le_trans (normr_ge0 _) aer_fit_projected_low.
have low : `|t|+1 <= auxiliary.
  have le := ler_normD s (-2).
  rewrite addrK normrN [ `|2:int|]ger0_norm // in le.
  apply: le_trans (lerD le (le_refl 1)) _.
  rewrite -addrA [ `|s|+_+4]addrAC.
  have first : `|s|+(2+1) <= `|s|+4 by rewrite lerD2l.
  by apply: le_trans first _; rewrite lerDl.
have z1 := aer_fit_wiener_order low (le_refl _) zc.
have [h [hc loc]] := aer_fit_projected_error (ex_intro _ _ z1) ac uc delta gc one two.
have z2 := aer_fit_multiply_smooth (le_trans
  (addr_ge0 (normr_ge0 _) ler01) low) zc zc.
have eps0 : 0 <= 2*eps by rewrite mulr_ge0.
have hi : T+1 <= T+2 by rewrite lerD2l.
have bg i j := aer_fit_wiener_order hi (le_refl _) (gb i j).
have sm := @aer_fit_jacobi_bound R m J G D Z T eps tp ep bg db zb.
have mp : 0 <= L0+cost B by rewrite !addr_ge0 ?mulr_ge0 ?ler0n.
have hc1 : S (s-2) h (L0+cost B) by rewrite addrK.
exact (@aer_fit_approximation R m J labels source first second c b B0 (2*eps)
  unit small s n T (sq z) (C0*C0) bottom top eps0 sm bb z2 a h A (L0+cost B)
  ap mp ac hc1 off loc).
Qed.
End FitProjected.
