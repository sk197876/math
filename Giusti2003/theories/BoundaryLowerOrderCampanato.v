(** Giusti (2003), section 10.3, (10.45) and Theorem 10.13.
    After a regular boundary change of variables, freeze the
    coefficient of the first-order term as well. In its centred
    moment, the frozen coefficient multiplies the centred gradient
    and the coefficient difference multiplies the uncentred one. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import InnerProductUP InnerNorm InnerNormInequalities InnerMetric
  Hom MeasureUP MeasureAlmostUP MeasureAlmostBasic PartialFunctionBasic PartialExtendedOrderLoci
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralComparison MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral RadialHolderExtensionPolar.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLowerOrderCampanato.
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

Theorem giusti_10_13_lower_order_centred_moment a b d C omega :
  0 <= C -> 0 <= omega -> (forall v, NY (P0 v) <= C*NH v) ->
  measure_almost_everywhere mu [set x | NY (P x (F x)-P0 (F x)) <= omega*NH (F x)] ->
  M (fun x => v x-v0) ->
  I (fun x => (NY (g x-g0))^+2) a -> I (fun x => (NH (F x-F0))^+2) b ->
  I (fun x => (NH (F x))^+2) d ->
  exists q, I (fun x => (NY (v x-v0))^+2) q /\ 0 <= q <= 3*(a+C^+2*b+omega^+2*d).
Proof.
move=> hC hOm hP0 hVar hV ha hb hd.
pose F1 x := g x-g0.
pose F2 x := P0 (F x-F0).
pose F3 x := P x (F x)-P0 (F x).
pose J x := 3*((NY (F1 x))^+2+C^+2*(NH (F x-F0))^+2+omega^+2*(NH (F x))^+2).
pose B := 3*(a+C^+2*b+omega^+2*d).
have eV x : v x-v0 = F1 x-F2 x-F3 x.
  rewrite /F1 /F2 /F3.
  have he : P0 (F x-F0) = P0 (F x)-P0 F0 := linearB P0 (F x) F0.
  rewrite he !opprB !addrA subrK.
  rewrite (addrAC (g x) (-P x (F x)) (P0 F0)).
  rewrite (addrAC (g x+P0 F0) (-P x (F x)) (-g0)).
  by rewrite (addrAC (g x) (-g0) (P0 F0)).
have hPt : measure_almost_everywhere mu [set x | (NY (v x-v0))^+2 <= J x].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hVar)=> x hx.
  have hT : NY (v x-v0) <= NY (F1 x)+NY (F2 x)+NY (F3 x).
    rewrite eV.
    have h1 := @inner_norm_triangle R Y _ hY (F1 x-F2 x) (-F3 x).
    have h2 := @inner_norm_triangle R Y _ hY (F1 x) (-F2 x).
    rewrite inner_normN in h1.
    rewrite inner_normN in h2.
    have h2' : NY (F1 x-F2 x)+NY (F3 x) <= NY (F1 x)+NY (F2 x)+NY (F3 x).
      by rewrite lerD2r; exact h2.
    exact: le_trans h1 h2'.
  have hX0 := inner_norm_nonnegative hY (F1 x).
  have hX1 := mulr_ge0 hC (inner_norm_nonnegative hH (F x-F0)).
  have hX2 := mulr_ge0 hOm (inner_norm_nonnegative hH (F x)).
  change (is_true (NY (F3 x) <= omega*NH (F x))) in hx.
  have hT0 := le_trans hT (lerD (lerD (lexx _) (hP0 (F x-F0))) hx).
  have hSq : (NY (v x-v0))^+2 <= (NY (F1 x)+C*NH (F x-F0)+omega*NH (F x))^+2.
    by rewrite (ler_sqr (inner_norm_nonnegative hY _) (addr_ge0 (addr_ge0 hX0 hX1) hX2)).
  apply: le_trans hSq _.
  rewrite /J -!(exprMn 2).
  have e0 (a1 a2 a3 : R) : 3*(a1^+2+a2^+2+a3^+2)-(a1+a2+a3)^+2 =
      (a1-a2)^+2+(a1-a3)^+2+(a2-a3)^+2 by ring.
  rewrite -subr_ge0 e0.
  exact: addr_ge0 (addr_ge0 (sqr_ge0 _) (sqr_ge0 _)) (sqr_ge0 _).
have hB1 := @real_total_integral_scale R E mu hm _ _ (C^+2) hb.
have hB2 := @real_total_integral_scale R E mu hm _ _ (omega^+2) hd.
have hS := @real_total_integral_add R E mu hm _ _ _ _
  (@real_total_integral_add R E mu hm _ _ _ _ ha hB1) hB2.
have hI : I J B := @real_total_integral_scale R E mu hm _ _ 3 hS.
pose Z x := (NY (v x-v0))^+2.
have hM := (@elliptic_total_l2_squared_integral R E mu Y dotY hY (fun x => v x-v0) hm hV).1.
have hLe : measure_almost_everywhere mu (partial_extended_le_locus (real_total_integrand Z) (real_total_integrand J)).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hPt)=> x hx.
  exists (Z x)%:E,(J x)%:E; split; first by rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin.
have hInt : exists c, is_measure_integral mu (real_total_integrand J) c /\ (c < +oo)%E.
  by exists B%:E; split=> //; rewrite ltry.
have [q [t [hq [ht hQT]]]] := @measurable_integral_comparison R E mu hm _ _ hM hI.1 hLe (or_introl hInt).
rewrite (measure_integral_unique ht hI) in hQT.
have hQ0 := @total_integral_nonnegative R E mu Z q hm (fun x => sqr_ge0 _) hq.
case: q hq hQT hQ0=> [q| |] hq hQT hQ0.
- by exists q; split=> //; move: hQT hQ0; rewrite !lee_fin=> -> ->.
- by rewrite leye_eq in hQT.
by rewrite leeNy_eq in hQ0.
Qed.
End BoundaryLowerOrderCampanato.
