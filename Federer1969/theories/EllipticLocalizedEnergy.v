(** Federer (1969), 5.2.3, p. 535: the energy inequalities
    for the localized derivative in a single ball. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal lra ring.
From Federer Require Import RealNormUP InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities HilbertFormCompactness Bilinear
  EllipticSystemForms EllipticCutoffIdentity
  MeasureUP MeasureIntegralUP MeasureIntegralComparison
  RealTotalCharacteristicBounds SummableRealFunctionUP
  SummableRealArithmetic SymmetricForms SymmetricOperatorNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LocalizedEnergy.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : S_m V R^o 2.
Variable phi : X -> R.
Variables u v : X -> V.
Local Notation a := (elliptic_form_value A).
Local Notation D := (fun x => u x + phi x *: v x).
Local Notation I := (fun (f : X -> R) (r : R) =>
  is_measure_integral mu (real_total_integrand f) r%:E).
Local Notation err :=
  (fun x => N (u x) ^+ 2 + 2 * `|phi x| * N (u x) * N (v x)).

(** Source for [elliptic_localized_energy_bound]: the first
    frozen-coefficient inequality in Federer 5.2.3, p. 535.
    The energy of the derivative of the localized test differs
    from the energy of the original derivatives with the
    squared cutoff weight by at most M times the error
    integral of the two product-rule terms. *)
Theorem elliptic_localized_energy_bound (M b w e : R) :
  (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R)
    A <= M%:E)%E ->
  I (fun x => a (D x) (D x)) b ->
  I (fun x => phi x ^+ 2 * a (v x) (v x)) w ->
  I err e ->
  b - M * e <= w.
Proof.
move=> hM hB hW hErr.
have hSum := real_total_integral_add hm hW
  (real_total_integral_scale hm M hErr).
have hComp := @measure_integral_monotone R X mu hm _ _ _ _ hB hSum.
have hPoint x : a (D x) (D x) <=
    phi x ^+ 2 * a (v x) (v x) + M * err x.
  have hh := @elliptic_local_cutoff_energy_difference R V A N hN
    M (phi x) (u x) (v x) hM.
  have hReal := le_trans (ler_norm _) hh.
  lra.
have hOrder := @real_total_pointwise_order_almost R X mu hm _ _ hPoint.
have hResult := hComp hOrder.
rewrite lee_fin in hResult.
lra.
Qed.
End LocalizedEnergy.
