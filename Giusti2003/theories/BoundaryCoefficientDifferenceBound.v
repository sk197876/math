(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    The Lipschitz bound on the coefficient gives a uniform bound
    on the coefficient-difference term in the tangential energy. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import Bilinear RealNormUP NormDifferentialUP DifferenceQuotientBasics
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator
  EllipticPartialEnergy MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ConjugateExponents LpConjugatePair TotalLpPairingBound VectorDaniellPairingMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoefficientDifferenceBound.
Variables (R : realType) (X H : lmodType R).
Variables (NX : X -> R) (NH : H -> R).
Hypotheses (hNX : is_real_norm NX) (hNH : is_real_norm NH).
Variable A : X -> S_m H R^o 2.
Variable U : set X.
Variable L : R.
Hypothesis hA : forall x y, U x -> U y ->
  (symmetric_operator_norm hNH.1 (fun z : R^o => (`|z|)%R) (A y-A x)%R
    <= (L*NX (y-x))%:E)%E.

Theorem giusti_10_1_coefficient_difference_bound x e t P Q :
  U x -> U (x+t*:e) -> t != 0 ->
  `|elliptic_form_value (difference_quotient_dir A e t x) P Q| <= L*NX e*NH P*NH Q.
Proof.
move=> hx hy ht.
have hDiff := @hA x (x+t*:e) hx hy.
rewrite addrAC subrr add0r (real_seminorm_scale hNX.1) in hDiff.
have h := @elliptic_form_value_bound R H NH hNH (A (x+t*:e)-A x)
  (L*(`|t|*NX e)) hDiff P Q.
rewrite /difference_quotient_dir /elliptic_form_value sform_scaleE scalar_scaleE normrM.
apply: le_trans (@ler_wpM2l R _ (normr_ge0 (t^-1)) _ _ h) _.
have eT : `|t^-1|*`|t| = 1.
  by rewrite -normrM mulVf // normr1.
have eC : `|t^-1|*(L*(`|t|*NX e)*NH P*NH Q) =
    (`|t^-1|*`|t|)*(L*NX e*NH P*NH Q) by ring.
by rewrite eC eT mul1r.
Qed.
End CoefficientDifferenceBound.

Section CoefficientDifferenceIntegral.
Variables (R : realType) (X H : lmodType R) (T : choiceType).
Variables (NX : X -> R) (NH : H -> R).
Hypotheses (hNX : is_real_norm NX) (hNH : is_real_norm NH).
Variable A : X -> S_m H R^o 2.
Variable U : set X.
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hA : forall x y, U x -> U y ->
  (symmetric_operator_norm hNH.1 (fun z : R^o => (`|z|)%R) (A y-A x)%R
    <= (L*NX (y-x))%:E)%E.
Variable mu : set T -> \bar R.
Hypothesis hMu : is_measure mu.
Variable x : T -> X.
Variables (e : X) (t : R).
Hypothesis hT : t != 0.
Local Notation F P Q := (fun y => elliptic_form_value (difference_quotient_dir A e t (x y)) (P y) (Q y)).
Local Notation two := ((2:R)%:E).
Local Notation size P := (fun y => NH (P y)).
Local Notation Lp P := (total_scalar_lp mu two (size P)).
Local Notation norm P := (finite_total_scalar_lp_norm mu two (size P)).

Theorem giusti_10_1_supported_coefficient_difference_integral_bound (P Q : T -> H) :
  (forall y, Q y <> 0 -> U (x y) /\ U (x y+t*:e)) ->
  Lp P -> Lp Q -> is_measure_measurable_function mu (real_total_integrand (F P Q)) ->
  exists b : R, is_measure_integral mu (real_total_integrand (F P Q)) b%:E /\
    `|b| <= L*NX e*norm P*norm Q.
Proof.
move=> hSupport hP hQ hMeas.
have hConj : is_lp_conjugate_pair two two.
  left; exists (2:R).
  have e2 : (2:R)-1 = 1 by ring.
  by rewrite /finite_conjugate_exponent e2 divr1 ltr1n.
have [a [ha hA0]] := @total_lp_pairing_integral_bound R T mu hMu two two
  (size P) (size Q) hConj hP hQ.
pose C := L*NX e.
have hC : 0 <= C := mulr_ge0 hL (real_seminorm_nonnegative hNX.1 e).
have hDom := @real_total_integral_scale R T mu hMu _ a C ha.
have hPt y : `|F P Q y| <= C*(NH (P y)*NH (Q y)).
  case: (eqVneq (Q y) 0)=> [hZero|/eqP hNonzero].
  - rewrite hZero (bil0r (elliptic_form_symmetric_bilinear (difference_quotient_dir A e t (x y))).1) normr0.
    by rewrite (real_seminorm_zero hNH.1) !mulr0.
  have hX := hSupport y hNonzero.
  rewrite mulrA.
  exact: (@giusti_10_1_coefficient_difference_bound R X H NX NH hNX hNH A U L hA
    (x y) e t (P y) (Q y) hX.1 hX.2 hT).
have [b [hb hB]] := @real_total_dominated_integral R T mu hMu _ _ _ hMeas hDom hPt.
exists b; split=> //.
rewrite -mulrA.
exact: le_trans hB (@ler_wpM2l R C hC _ _ (le_trans (ler_norm a) hA0)).
Qed.
Theorem giusti_10_1_coefficient_difference_integral_bound
    (hX : forall y, U (x y) /\ U (x y+t*:e)) (P Q : T -> H) :
  Lp P -> Lp Q -> is_measure_measurable_function mu (real_total_integrand (F P Q)) ->
  exists b : R, is_measure_integral mu (real_total_integrand (F P Q)) b%:E /\
    `|b| <= L*NX e*norm P*norm Q.
Proof.
exact: (@giusti_10_1_supported_coefficient_difference_integral_bound P Q (fun y _ => hX y)).
Qed.
End CoefficientDifferenceIntegral.
