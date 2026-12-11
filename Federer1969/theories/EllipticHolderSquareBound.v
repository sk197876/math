(** Federer (1969), 5.2.2, p. 533. The common square-integral
    and Hölder bounds give bounded values of the derivative
    at each point of the open set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import InnerProductUP InnerNorm InnerNormInequalities InnerMetric
  RealPower PartialFunctionBasic SummableRealFunctionUP
  ExtendedRealOrderTopology MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  NonnegativeIntegralSetBound HolderConstant.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [elliptic_squared_integral_small_value]: Federer
    5.2.2, p. 533, just before the subsequence selection.
    If the square integral lies below a threshold times the mass
    of a neighbourhood, some value on that neighbourhood is
    below the corresponding norm threshold. *)
Lemma elliptic_squared_integral_small_value (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (g : X -> R) (B : set X) (a : \bar R) (d : R) :
  (forall x, (0<=g x)%R) -> (0<d)%R ->
  is_measure_integral mu (real_total_integrand (fun x => ((g x)^+2)%R)) a ->
  a < (d^+2)%R%:E*mu B ->
  exists x, B x /\ (g x<d)%R.
Proof.
move=> hg hd ha hlt.
have [hex|hn] := pselect (exists x, B x /\ (g x<d)%R); first exact: hex.
exfalso.
have hI : is_measure_integral mu
    (partial_function_total (fun x => (g x ^+ 2)%R%:E)) a.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ ha)=> x y.
  exact: real_total_integrand_graph.
have hLower x : B x -> ((d^+2)%R%:E <= ((g x)^+2)%R%:E).
  move=> hx; rewrite lee_fin (ler_sqr (ltW hd) (hg x)).
  rewrite leNgt; apply/negP=> hbad.
  by apply: hn; exists x.
have hc : (0<d^+2)%R by rewrite exprn_gt0.
have hPositive x : 0 <= ((g x)^+2)%R%:E by rewrite lee_fin sqr_ge0.
have hBound := @nonnegative_integral_arbitrary_set_bound R X mu hm
  (fun x => ((g x)^+2)%R%:E) B _ a hPositive
  hc hLower hI.
by move: hlt; rewrite ltNge hBound.
Qed.

(** Source for [elliptic_holder_pointwise_square_bound]: Federer 5.2.2,
    p. 533, the derivative family has bounded values on a neighbourhood
    of each point. One small value there and the common Hölder bound
    control the value at its centre. *)
Theorem elliptic_holder_pointwise_square_bound (R : realType)
    (X : metricType R) (V : lmodType R)
    (P : V -> V -> R) (hP : is_inner_product P)
    (mu : set X -> \bar R) (hm : is_measure mu) (U B : set X)
    (f : X -> inner_metric_space hP) (b : X)
    (delta c r d : R) (a : \bar R) :
  U b -> B `<=` U -> (0 < delta)%R -> (0 <= r)%R -> (0 < d)%R ->
  (forall x, B x -> (mdist b x <= r)%R) ->
  is_holder_bound U f delta c ->
  is_measure_integral mu (real_total_integrand (fun x => ((inner_norm hP (f x))^+2)%R)) a ->
  a < (d^+2)%R%:E*mu B ->
  (inner_norm hP (f b) < d+c*real_power r delta)%R.
Proof.
move=> hb hBU hdelta hr hd hdist hHolder hI hlt.
have [x [hx hxSmall]] := @elliptic_squared_integral_small_value R X
  mu hm (fun y => inner_norm hP (f y)) B a d (fun y => inner_norm_nonnegative hP (f y)) hd hI hlt.
have hRaw := hHolder.2 b x hb (hBU x hx).
rewrite inner_metric_distanceE in hRaw.
have hScale := @real_power_monotone R (mdist b x) r delta
  (mdist_ge0 b x) (hdist x hx) hdelta.
have hError := le_trans hRaw (ler_wpM2l hHolder.1 hScale).
have hTriangle := inner_norm_triangle hP (f b-f x) (f x).
rewrite subrK in hTriangle.
have hTarget : (c*real_power r delta+inner_norm hP (f x) < d+c*real_power r delta)%R.
  by rewrite [(c*real_power r delta+_)%R]addrC ltrD2r.
exact: (le_lt_trans (le_trans hTriangle (lerD hError (lexx _))) hTarget).
Qed.
