(** Giusti (2003), Proposition 10.1 and Theorem 10.3, (10.11).
    Recover the squared norm of the cutoff gradient quotient
    from the tested squared norm and the cutoff error. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities SymmetricForms EllipticSystemForms MeasureUP MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryTestedEnergyEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPrincipalMoment.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation NH := (inner_norm hDot).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable zeta : X -> R.
Variables P Z : X -> H.
Local Notation W := (giusti_10_1_cutoff_gradient zeta P Z).
Local Notation Pcut := (fun x => zeta x*:P x).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Sq f := (fun x => (NH (f x))^+2).

Lemma giusti_10_3_cutoff_principal_square_moment (a b : R) :
  is_measure_measurable_function mu (real_total_integrand (Sq Pcut)) ->
  I (Sq W) a -> I (Sq Z) b ->
  exists h : R, I (Sq Pcut) h /\ `|h| <= 2*(a+b).
Proof.
move=> hMeas hA hB.
have hDom := @real_total_integral_scale R X mu hm _ _ 2 (real_total_integral_add hm hA hB).
apply: (@real_total_dominated_integral R X mu hm _ _ _ hMeas hDom)=> x.
have eW : Pcut x = W x-Z x by rewrite /giusti_10_1_cutoff_gradient addrK.
rewrite (ger0_norm (sqr_ge0 _)) eW.
have hTri : NH (W x-Z x) <= NH (W x)+NH (Z x).
  by move: (inner_norm_triangle hDot (W x) (-Z x)); rewrite inner_normN.
have hS0 : 0 <= NH (W x)+NH (Z x) by rewrite addr_ge0 ?inner_norm_nonnegative.
have h := hTri; rewrite -(ler_sqr (inner_norm_nonnegative hDot _) hS0) in h.
have e : 2*((NH (W x))^+2+(NH (Z x))^+2)-(NH (W x)+NH (Z x))^+2 =
    (NH (W x)-NH (Z x))^+2 by ring.
apply: le_trans h _.
by rewrite -subr_ge0 e sqr_ge0.
Qed.
Variable A : X -> S_m H R^o 2.
Local Notation pair f g := (fun x => elliptic_form_value (A x) (f x) (g x)).
Local Notation V := (giusti_10_1_squared_cutoff_gradient zeta P Z).

Theorem giusti_10_3_tangential_principal_tested_estimate (comm : X -> R)
    (alpha M Wnorm Znorm C F a d b s r : R) :
  0 < alpha -> I (pair P V) b -> I (pair Z Z) d -> I (pair W W) a ->
  I comm s -> I (fun x => pair P V x+comm x) (-r) ->
  alpha*Wnorm^+2 <= a -> d <= M*Znorm^+2 ->
  `|s| <= C*(Wnorm+Znorm) -> `|r| <= F*(Wnorm+Znorm) ->
  I (Sq W) (Wnorm^+2) -> I (Sq Z) (Znorm^+2) ->
  is_measure_measurable_function mu (real_total_integrand (Sq Pcut)) ->
  exists h, I (Sq Pcut) h /\
    h <= 2*((2*M+1)/alpha+1)*Znorm^+2+2*((alpha+1)/alpha^+2)*(C+F)^+2.
Proof.
move=> hAlpha hb hd ha hs hTest hFrozen hLocal hComm hLoad hW hZ hMeas.
have hBound := @giusti_10_1_tested_energy_estimate R X H mu hm A zeta P Z comm
  alpha M Wnorm Znorm C F a d b s r hAlpha hb hd ha hs hTest hFrozen hLocal hComm hLoad.
have [h [hH hB]] := @giusti_10_3_cutoff_principal_square_moment (Wnorm^+2) (Znorm^+2) hMeas hW hZ.
exists h; split=> //.
apply: le_trans (ler_norm _) _.
apply: le_trans hB _.
have hh := ler_wpM2l (@ler0n R 2) (lerD hBound (lexx (Znorm^+2))).
apply: le_trans hh _.
have hEq :
  2*(((2*M+1)/alpha)*Znorm^+2+((alpha+1)/alpha^+2)*(C+F)^+2+Znorm^+2) =
  2*((2*M+1)/alpha+1)*Znorm^+2+2*((alpha+1)/alpha^+2)*(C+F)^+2 by ring.
by rewrite hEq.
Qed.
End BoundaryPrincipalMoment.
