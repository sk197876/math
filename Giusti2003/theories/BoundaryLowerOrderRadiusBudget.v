(** Giusti (2003), section 10.3, the regular-boundary argument.
    In the lower-order term of the flattened equation, variation
    of the differentiated coefficients gains two powers of the
    radius in the quadratic moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import InnerProductUP InnerMetric InnerNorm Hom
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP RealPower RealPowerNaturalHausdorff RealPowerExponentOrder RealPowerSuccessor.
From Giusti2003 Require Import BoundaryLowerOrderCampanato.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLowerOrderRadiusBudget.
Variables (R : realType) (E : choiceType) (H Y : lmodType R).
Variables (dotH : H -> H -> R) (dotY : Y -> Y -> R).
Hypotheses (hH : is_inner_product dotH) (hY : is_inner_product dotY).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation YT := (inner_metric_space hY).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M g := (is_measure_measurable_function mu (partial_function_total (g : E -> YT))).
Variables (P : E -> Hom H Y) (P0 : Hom H Y) (F : E -> H) (g : E -> Y).
Variables (F0 : H) (g0 : Y).
Local Notation v x := (g x-P x (F x)).
Local Notation v0 := (g0-P0 F0).

Theorem giusti_10_13_lower_order_radius_budget s beta lambda a b d A B D C L :
  0 < s -> s <= 1 -> 0 < lambda -> lambda <= beta+2 ->
  0 <= D -> 0 <= C -> 0 <= L ->
  (forall v, NY (P0 v) <= C*NH v) ->
  measure_almost_everywhere mu [set x | NY (P x (F x)-P0 (F x)) <= (L*s)*NH (F x)] ->
  M (fun x => v x-v0) ->
  I (fun x => (NY (g x-g0))^+2) a -> a <= A*real_power s lambda ->
  I (fun x => (NH (F x-F0))^+2) b -> b <= B*real_power s lambda ->
  I (fun x => (NH (F x))^+2) d -> d <= D*real_power s beta ->
  exists q, I (fun x => (NY (v x-v0))^+2) q /\
    0 <= q <= 3*(A+C^+2*B+L^+2*D)*real_power s lambda.
Proof.
move=> hs hs1 hLambda hExp hD hC hL hP0 hVar hv ha haA hb hbB hd hdD.
have hLs := mulr_ge0 hL (ltW hs).
have [q [hq /andP[hq0 hQ]]] := @giusti_10_13_lower_order_centred_moment R E H Y dotH dotY
  hH hY mu hm P P0 F g F0 g0 a b d C (L*s) hC hLs hP0 hVar hv ha hb hd.
have hD0 : (L*s)^+2*d <= (L^+2*D)*real_power s lambda.
  apply: le_trans (@ler_wpM2l R _ (sqr_ge0 _) _ _ hdD) _.
  have e0 : (L*s)^+2*(D*real_power s beta) = (L^+2*D)*real_power s (beta+2).
    rewrite exprMn real_power_add_exponents_positive //.
    rewrite (@real_power_natural_exponent R s 2 (ltW hs)).
    ring.
  rewrite e0.
  apply: (@ler_wpM2l R _ (mulr_ge0 (sqr_ge0 _) hD)).
  exact: (@real_power_exponent_order_below_one R s lambda (beta+2) (ltW hs) hs1 hLambda hExp).
exists q; split; first exact hq.
apply/andP; split; first exact hq0.
apply: le_trans hQ _.
have e : 3*(A+C^+2*B+L^+2*D)*real_power s lambda =
    3*(A*real_power s lambda+C^+2*(B*real_power s lambda)+(L^+2*D)*real_power s lambda)
  by ring.
rewrite e.
apply: (@ler_wpM2l R _ (ler0n R 3)).
exact: lerD (lerD haA (@ler_wpM2l R _ (sqr_ge0 _) _ _ hbB)) hD0.
Qed.
End BoundaryLowerOrderRadiusBudget.
