(** Federer (1969), 5.2.3, p. 535: the error caused by
    localizing the gradient is controlled by the local
    values of the two L² norms and the cutoff bounds. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals constructive_ereal
  lra ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralComparison
  RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic EllipticEnergyEstimates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LocalError.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables (phi u f g : X -> R).
Local Notation I := (fun (f : X -> R) (r : R) =>
  is_measure_integral mu (real_total_integrand f) r%:E).
Local Notation error := (fun x => u x ^+ 2 + 2 * `|phi x| * u x * g x).

(** Source for [elliptic_localization_error_bound]: the
    error estimate in the middle of Federer 5.2.3, p. 535.
    The variable k is the square root of epsilon^(-m), u is
    |D(phi)theta|, and a and b are the two local L² norms. *)
Theorem elliptic_localization_error_bound (e k C a b ab delta P err : R) :
  0 <= C -> 0 <= k -> 0 < e ->
  0 < P -> C ^+ 2 <= P -> C ^+ 4 = P * delta ->
  (forall x, 0 <= u x) -> (forall x, 0 <= g x) ->
  (forall x, `|phi x| <= C * k) ->
  (forall x, u x <= C * k * e^-1 * f x) ->
  I (fun x => f x ^+ 2) (a ^+ 2) -> I (fun x => f x * g x) ab -> ab <= a * b ->
  I error err ->
  err <= k ^+ 2 * (2 * P * (e^-1 * a) ^+ 2 + delta * b ^+ 2).
Proof.
move=> hC hk he hP hCP hPdelta hu hg hPhi hU hFa hFG hab hErr.
pose V := C * k * e^-1.
have hV x : 0 <= V * f x := le_trans (hu x) (hU x).
have hPoint x : error x <= V ^+ 2 * f x ^+ 2 + (2 * C * k * V) * (f x * g x).
  have hSq : u x ^+ 2 <= (V * f x) ^+ 2 by rewrite (ler_sqr (hu x) (hV x)); exact: hU.
  have hProduct := ler_pM (normr_ge0 (phi x)) (hu x) (hPhi x) (hU x).
  have hProd2 := ler_wpM2r (hg x) hProduct.
  have hTwo : (0 <= 2 :> R) by rewrite ler0n.
  have hProd3 := ler_wpM2l hTwo hProd2.
  rewrite exprMn in hSq.
  have hLeft : 2 * (`|phi x| * u x * g x) =
      2 * `|phi x| * u x * g x by ring.
  have hRight : 2 * ((C * k) * (V * f x) * g x) =
      (2 * C * k * V) * (f x * g x) by ring.
  rewrite hLeft hRight in hProd3.
  exact: lerD hSq hProd3.
have hUpper := real_total_integral_add hm
  (real_total_integral_scale hm (V ^+ 2) hFa)
  (real_total_integral_scale hm (2 * C * k * V) hFG).
have hMono := @measure_integral_monotone R X mu hm _ _ _ _ hErr hUpper
  (@real_total_pointwise_order_almost R X mu hm _ _ hPoint).
rewrite lee_fin in hMono.
have hFac : 0 <= 2 * C * k * V.
  have heI : 0 <= e^-1 by rewrite invr_ge0; exact: ltW he.
  by rewrite /V !mulr_ge0 // ler0n.
have hEarlier := ler_wpM2l hFac hab.
have hErrBound : err <= V ^+ 2 * a ^+ 2 + 2 * C * k * V * (a * b) by lra.
have hAbsorb : C ^+ 2 * (e^-1 * a) ^+ 2 + 2 * C ^+ 2 * (e^-1 * a) * b <=
    2 * P * (e^-1 * a) ^+ 2 + delta * b ^+ 2.
  apply: (@garding_local_error_absorption R (C ^+ 2) P delta (e^-1 * a) b hP hCP _).
  rewrite -hPdelta; ring.
apply: le_trans hErrBound _.
have hEq : V ^+ 2 * a ^+ 2 + 2 * C * k * V * (a * b) =
    k ^+ 2 * (C ^+ 2 * (e^-1 * a) ^+ 2 + 2 * C ^+ 2 * (e^-1 * a) * b).
  rewrite /V; ring.
have hScaled : k ^+ 2 * (C ^+ 2 * (e^-1 * a) ^+ 2 + 2 * C ^+ 2 * (e^-1 * a) * b) <=
    k ^+ 2 * (2 * P * (e^-1 * a) ^+ 2 + delta * b ^+ 2) :=
  ler_wpM2l (sqr_ge0 k) hAbsorb.
by rewrite hEq.
Qed.
(** Source for [elliptic_localization_error_from_squares]:
    the last bound in the middle of Federer 5.2.3, p. 535,
    after Young's inequality is applied to the product.
    The source integrals are exactly the two local squared
    norms and may include a ball cutoff in their fields. *)
Theorem elliptic_localization_error_from_squares (e k C a b delta P err : R) :
  0 <= C -> 0 <= k -> 0 < e -> 0 < P -> C ^+ 2 <= P -> C ^+ 4 = P * delta ->
  (forall x, 0 <= u x) -> (forall x, 0 <= g x) ->
  (forall x, `|phi x| <= C * k) ->
  (forall x, u x <= C * k * e^-1 * f x) ->
  I (fun x => f x ^+ 2) a -> I (fun x => g x ^+ 2) b ->
  I error err ->
  err <= k ^+ 2 * (2 * P * e^-1 ^+ 2 * a + delta * b).
Proof.
move=> hC hk he hP hCP hPdelta hu hg hPhi hU ha hb hErr.
have hSquare : (C ^+ 2) ^+ 2 = P * delta by rewrite -hPdelta; ring.
have hPoint x : error x <=
    k ^+ 2 * (2 * P * e^-1 ^+ 2 * f x ^+ 2 + delta * g x ^+ 2).
  pose w := e^-1 * f x.
  have hUp : u x <= C * k * w by rewrite /w mulrA; exact: hU.
  have hNonneg := le_trans (hu x) hUp.
  have hNorm1 := ler_pM (normr_ge0 (phi x)) (hu x) (hPhi x) hUp.
  have hNorm2 := ler_wpM2r (hg x) hNorm1.
  have hNorm3 := ler_wpM2l (@ler0n R 2) hNorm2.
  have hSq : u x ^+ 2 <= (C * k * w) ^+ 2.
    by rewrite (ler_sqr (hu x) hNonneg).
  have hEarly : error x <= k ^+ 2 *
      (C ^+ 2 * w ^+ 2 + 2 * C ^+ 2 * w * g x).
    have hLeft : 2 * (`|phi x| * u x * g x) =
      2 * `|phi x| * u x * g x by ring.
    have hR1 : (C * k * w)^+2 = k^+2 * (C^+2 * w^+2) by ring.
    have hR2 : 2 * ((C * k) * (C * k * w) * g x) =
      k^+2 * (2 * C^+2 * w * g x) by ring.
    rewrite hR1 in hSq; rewrite hLeft hR2 in hNorm3.
    rewrite mulrDr; exact: lerD hSq hNorm3.
  have hYoung := @garding_local_error_absorption R (C ^+ 2) P delta w (g x)
    hP hCP hSquare.
  have hLater := ler_wpM2l (sqr_ge0 k) hYoung.
  apply: le_trans hEarly _.
  have hTerm : 2 * P * w ^+ 2 = 2 * P * e^-1 ^+ 2 * f x ^+ 2.
    rewrite /w exprMn; ring.
  by rewrite hTerm in hLater.
have hUpper := real_total_integral_scale hm (k ^+ 2)
  (real_total_integral_add hm (real_total_integral_scale hm (2 * P * e^-1 ^+ 2) ha)
    (real_total_integral_scale hm delta hb)).
have h := @measure_integral_monotone R X mu hm _ _ _ _ hErr hUpper
  (@real_total_pointwise_order_almost R X mu hm _ _ hPoint).
by move: h; rewrite lee_fin.
Qed.
End LocalError.
