(** Giusti (2003), section 8.4, p. 274, and Proposition 10.1,
    pp. 350–351. Bounds for the difference quotients of smooth
    tests pass to the limit in quadratic mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness MeasureUP MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic MeasureLpNormUP MeasureLpNorm MeasureLpNormTotal MeasurableTotalNormedArithmetic
  EllipticL2 VectorDaniellHypotheses SeparableTargetNormedMeasurability SummableRealFunctionUP ExtendedRealOrderLimit RealErrorOrderLimit.
From Giusti2003 Require Import BoundaryEnergyPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuadraticMeanNormLimit.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation hN := (inner_norm_real_norm hDot).
Hypothesis hSep : is_separable_normed_space hN.
Local Notation T := (inner_metric_space hDot).
Local Notation W := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : X -> T))).
Local Notation L f := (measure_lp_norm mu N 2 (partial_function_total (f : X -> W))).
Local Notation Sq f := (fun x => (N (f x))^+2).
Local Notation Lim z a := (extended_order_limit (fun j => (z j)%:E) a%:E).

Lemma giusti_quadratic_mean_reverse_triangle (f g : X -> V) (a b e : R) :
  M f -> M g -> M (fun x => f x-g x) ->
  0 <= a -> 0 <= b -> 0 <= e ->
  I (Sq f) a -> I (Sq g) b -> I (Sq (fun x => f x-g x)) e ->
  `|Num.sqrt a-Num.sqrt b| <= Num.sqrt e.
Proof.
move=> hF hG hE ha hb he hA hB hDiff.
pose d x := f x-g x.
have [D [hCount hDense]] := hSep.
have hMeas q hq := @separable_target_measurable_normed R X V N hN D mu hm
  (partial_function_total (q : X -> W)) hCount hDense
  (elliptic_inner_norm_measurable hm hq).
have mf := hMeas f hF.
have mg := hMeas g hG.
have md := hMeas d hE.
have hFn : L f = (Num.sqrt a)%:E := giusti_quadratic_mean_norm hm ha hF hA.
have hGn : L g = (Num.sqrt b)%:E := giusti_quadratic_mean_norm hm hb hG hB.
have hDn : L d = (Num.sqrt e)%:E := giusti_quadratic_mean_norm hm he hE hDiff.
have hp : (1:R) <= 2 by rewrite ler1n.
have eF : (fun x : X => d x+g x) = f by apply: funext=> x; rewrite /d subrK.
have hFle := @total_lp_norm_triangle R X V N hN mu hm 2 hp d g md mg.
rewrite eF hFn hDn hGn -EFinD lee_fin in hFle.
have hMd := @measurable_normed_total_scale R X V N hN mu hm (-1) d md.
have hNd := @total_lp_norm_scale R X V N hN mu hm 2 hp (-1) d md.
rewrite hDn normrN normr1 mul1e in hNd.
have eG : (fun x : X => (-1)*:d x+f x) = g.
  by apply: funext=> x; rewrite /d scaleN1r opprB subrK.
have hGle := @total_lp_norm_triangle R X V N hN mu hm 2 hp
  (fun x => (-1)*:d x) f hMd mf.
rewrite eG hGn hNd hFn -EFinD lee_fin in hGle.
rewrite ler_distl; apply/andP; split.
- by rewrite lerBlDr addrC; exact: hGle.
by rewrite addrC; exact: hFle.
Qed.

Theorem giusti_quadratic_mean_norm_limit (f : X -> V) (g : nat -> X -> V) a
    (b e : nat -> R) :
  M f -> 0 <= a -> I (Sq f) a ->
  (forall j, M (g j) /\ 0 <= b j /\ I (Sq (g j)) (b j)) ->
  (forall j, M (fun x => g j x-f x) /\ 0 <= e j /\ I (Sq (fun x => g j x-f x)) (e j)) ->
  Lim e 0 -> Lim (fun j => Num.sqrt (b j)) (Num.sqrt a).
Proof.
move=> hF ha hA hg hd hLim.
apply: real_error_extended_order_limit=> eps heps.
have he2 : 0 < eps^+2 by rewrite exprn_gt0.
have [J hJ] := @extended_finite_order_limit_error R e 0 (eps^+2) hLim he2.
exists J=> j hj.
have [hG [hb hB]] := hg j.
have [hD [he hE]] := hd j.
apply: le_lt_trans (@giusti_quadratic_mean_reverse_triangle (g j) f (b j) a (e j)
  hG hF hD hb ha he hB hA hE) _.
have h := hJ j hj.
rewrite subr0 (ger0_norm he) in h.
rewrite -(ltr_sqr (sqrtr_ge0 _) (ltW heps)) sqr_sqrtr //.
Qed.
End QuadraticMeanNormLimit.
