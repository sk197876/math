(** Menne (2013), Lemma 3.6, p. 725. Bound the mean of a weak
    derivative using its signed test identity and its deviation
    from that mean. This gives the local lower-order estimate
    used in the final absorption. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientMeanLoneTest.
Variables (R : realType) (T : choiceType).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma menne_3_6_gradient_lone_from_test (u f phi psi : T -> R) b a e g z mass m L :
  0 <= mass -> 0 < m -> 0 <= L -> mu setT=mass%:E ->
  (forall x, 0 <= phi x <= 1) -> (forall x, `|psi x| <= L) ->
  I (fun x => `|u x|) a -> I (fun x => `|f x-b|) e -> I (fun x => `|f x|) g ->
  I phi m -> I (fun x => f x*phi x) z -> I (fun x => u x*psi x) (-z) ->
  g <= e+(mass/m)*(e+L*a).
Proof.
move=> hm0 hmPos hL hMass hPhi hPsi hu he hf hPhiI hD hU.
have hA := @real_total_integral_scale R T mu hm _ _ L hu.
have hUA x : `|u x*psi x| <= L*`|u x|.
   rewrite normrM mulrC.
  exact: (ler_wpM2r (normr_ge0 (u x)) (hPsi x)).
have [z1 [hz1 hZ1]] := @real_total_dominated_integral R T mu hm _ _ _ hU.1 hA hUA.
have eZ := EFin_inj (measure_integral_unique hz1 hU).
have hZ : `|z| <= L*a by move: hZ1; rewrite eZ normrN.
have hPhiB := @real_total_integral_scale R T mu hm phi m b hPhiI.
have hErr0 := @real_total_integral_subtract R T mu hm _ _ _ _ hD hPhiB.
have hErr : I (fun x => (f x-b)*phi x) (z-b * m).
  apply: (measure_integral_graph_equivalent _ hErr0)=> x y.
  by rewrite !real_total_integrand_graph mulrBl.
have hEY x : `|(f x-b)*phi x| <= `|f x-b|.
  have /andP [hx0 hx1] := hPhi x.
  rewrite normrM (ger0_norm hx0).
  by move: (ler_wpM2l (normr_ge0 (f x-b)) hx1); rewrite mulr1.
have [c [hc hC]] := @real_total_dominated_integral R T mu hm _ _ _ hErr.1 he hEY.
have eC := EFin_inj (measure_integral_unique hc hErr).
rewrite eC in hC.
have hbM : `|b| * m <= e+L*a.
  rewrite -(ger0_norm (ltW hmPos)) -normrM.
  have eB : b * m = -(z-b * m)+z by ring.
  rewrite eB; apply: le_trans (ler_normD _ _) _.
  by rewrite normrN; exact: lerD hC hZ.
have hb : `|b| <= (e+L*a)/m by rewrite ler_pdivlMr.
have hConst0 := @finite_measure_constant_integral R T mu hm mass `|b| hMass.
have hConst : I (fun _ => `|b|) (`|b| * mass).
  apply: (measure_integral_graph_equivalent _ hConst0)=> x y.
  by rewrite real_total_integrand_graph.
have hSum := @real_total_integral_add R T mu hm _ _ _ _ he hConst.
have hUF x : `|(`|f x|)| <= `|f x-b|+`|b|.
  rewrite (ger0_norm (normr_ge0 (f x))).
  have ef : f x=(f x-b)+b by rewrite subrK.
  rewrite {1}ef; exact: ler_normD.
have [g0 [hg0 hgB]] := @real_total_dominated_integral R T mu hm _ _ _ hf.1 hSum hUF.
have eG := EFin_inj (measure_integral_unique hg0 hf).
have hG : g <= e+`|b| * mass by rewrite -(eG); exact: le_trans (ler_norm g0) hgB.
apply: le_trans hG _.
apply: lerD; first exact: lexx.
have eMass : (mass/m)*(e+L*a)=((e+L*a)/m)*mass by ring.
rewrite eMass.
exact (ler_wpM2r hm0 hb).
Qed.
End GradientMeanLoneTest.
