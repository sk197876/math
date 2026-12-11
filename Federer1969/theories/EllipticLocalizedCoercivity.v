(** Federer (1969), 5.2.3, p. 535: the energy inequalities
    for the localized derivative in a single ball. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal lra ring.
From Federer Require Import RealNormUP InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities HilbertFormCompactness Bilinear
  EllipticSystemForms EllipticLocalizedEnergy
  MeasureUP MeasureIntegralUP MeasureIntegralComparison
  RealTotalCharacteristicBounds SummableRealFunctionUP
  SummableRealArithmetic SymmetricForms SymmetricOperatorNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LocalizedCoercivity.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable Q : V -> V -> R.
Hypothesis hQ : is_inner_product Q.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : S_m V R^o 2.
Variable phi : X -> R.
Variables u v : X -> V.
Local Notation N := (inner_norm hQ).
Local Notation a := (elliptic_form_value A).
Local Notation D := (fun x => u x + phi x *: v x).
Local Notation I := (fun (f : X -> R) (r : R) =>
  is_measure_integral mu (real_total_integrand f) r%:E).
Local Notation err :=
  (fun x => N (u x) ^+ 2 + 2 * `|phi x| * N (u x) * N (v x)).

(** Source for [elliptic_localized_coercivity]: the second
    frozen-coefficient inequality on p. 535 of Federer 5.2.3.
    Both the coefficient energy and the Hilbert square have
    the same product-rule error integral. *)
Theorem elliptic_localized_coercivity (M c b w e g z : R) :
  0 <= c ->
  (symmetric_operator_norm (inner_norm_real_norm hQ).1
    (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
  I (fun x => a (D x) (D x)) b ->
  I (fun x => phi x ^+ 2 * a (v x) (v x)) w ->
  I err e ->
  I (fun x => (N (D x)) ^+ 2) g ->
  I (fun x => phi x ^+ 2 * (N (v x)) ^+ 2) z ->
  c * g <= b -> c * z - (c + M) * e <= w.
Proof.
move=> hc hM hB hW hErr hGrad hWeighted hStrong.
have hEnergy := @elliptic_localized_energy_bound R X V N
  (inner_norm_real_norm hQ) mu hm A phi u v M b w e hM hB hW hErr.
have hPoint x : phi x ^+ 2 * (N (v x)) ^+ 2 <=
    (N (D x)) ^+ 2 + err x.
  have hExpand : N (D x) ^+ 2 = Q (u x) (u x) + 2 * phi x * Q (v x) (u x) +
      phi x ^+ 2 * Q (v x) (v x).
    rewrite inner_norm_sqr (bilDl (inner_bilinear hQ))
      !(bilDr (inner_bilinear hQ)) !(bilZl (inner_bilinear hQ))
      !(bilZr (inner_bilinear hQ)) (inner_symmetric hQ (u x) (v x)).
    change ((Q (u x) (u x) + phi x * Q (v x) (u x)) +
      (phi x * Q (v x) (u x) + phi x * (phi x * Q (v x) (v x))) =
      Q (u x) (u x) + 2 * phi x * Q (v x) (u x) + phi x ^+ 2 * Q (v x) (v x)).
    ring.
  rewrite hExpand (inner_norm_sqr hQ (v x)).
  have hC := inner_cauchy hQ (v x) (u x).
  have hQNeg := ler_norm (- Q (v x) (u x)).
  rewrite normrN in hQNeg.
  have hCross : - (phi x * Q (v x) (u x)) <=
      `|phi x| * (N (v x) * N (u x)).
    case: (leP 0 (phi x))=> hPhi.
    + rewrite (ger0_norm hPhi).
      have hMul := ler_wpM2l hPhi (le_trans hQNeg hC).
      by rewrite mulrN in hMul.
    rewrite (ler0_norm (ltW hPhi)).
    have hNeg : 0 <= - phi x by rewrite oppr_ge0; exact: ltW hPhi.
    have hMul := ler_wpM2l hNeg (le_trans (ler_norm _) hC).
    by rewrite mulNr in hMul.
  have hU : 0 <= Q (u x) (u x) by rewrite -inner_norm_sqr; exact: sqr_ge0.
  have hUN : 0 <= (N (u x)) ^+ 2 := sqr_ge0 _.
  nra.
have hSum := real_total_integral_add hm hGrad hErr.
have hOrder := @real_total_pointwise_order_almost R X mu hm _ _ hPoint.
have hBound := @measure_integral_monotone R X mu hm _ _ _ _
  hWeighted hSum hOrder.
rewrite lee_fin in hBound.
have hScaled := ler_wpM2l hc hBound.
nra.
Qed.
End LocalizedCoercivity.
