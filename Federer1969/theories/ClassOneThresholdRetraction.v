(** Federer (1969), 4.1.29, p. 387: the displayed identity/level
    retraction is locally Lipschitz on D union V. The original class-n
    level retraction supplies class one when n is positive. The proof
    uses convex balls inside its open domain and the exact segment
    crossing estimate, avoiding a distance to an empty complement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormClassOneLocalLipschitz NormLinearDomainLaws
  InnerConvex LipschitzUP LipschitzBasic
  LipschitzNeighbourhoodRetractUP MetricThresholdRetraction
  SuperlevelSeparationGeometry NormSegmentLevelCrossing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [class_one_threshold_retraction_local_lipschitz]:
    the actual map g of 4.1.29, p. 387, is locally Lipschitz.
    Only the given open V, the actual scalar level and class-one map
    on V occur in the supporting hypotheses. A regular value and
    the neighbourhood retraction theorem supply these data later. *)
Theorem class_one_threshold_retraction_local_lipschitz (R : realType)
    (X : lmodType R) (N : X -> R) (hN : is_real_norm N)
    (psi : real_norm_metric_space hN -> R^o) (r : R)
    (V : set (real_norm_metric_space hN)) (f : X -> X) :
  continuous psi -> open V -> norm_class_one N N V f ->
  (forall x, psi x = r -> V x /\ f x = x) ->
  @is_locally_metric_lipschitz R (real_norm_metric_space hN)
    (real_norm_metric_space hN) ([set x | r <= psi x] `|` V)
    (metric_threshold_retraction R X psi r f).
Proof.
move=> hPsi hV hClass hLevel a ha.
pose XT := real_norm_metric_space hN.
pose Domain := [set x : XT | r <= psi x] `|` V.
pose g := metric_threshold_retraction R X psi r f.
case: (pselect (V a))=> hVa.
- have [mu [d [hMu [hD [hInside hBound]]]]] :=
    @norm_class_one_local_lipschitz R X X N N hN hN V f a hVa hClass.
  pose S : set XT := [set x | N (x-a)<d].
  have hS : nbhs (a:XT) S.
    apply: (metricType_numDomainType.nbhs_mdistP (a:XT) S).2.
    exists d; first exact: hD.
    move=> x hx; change (is_true (N (a-x)<d)) in hx.
    change (is_true (N (x-a)<d)).
    by rewrite (real_seminorm_subtract hN.1 x a).
  have hF : @is_metric_lipschitz_bound R XT XT S f mu.
    split; first exact: ltW hMu.
    move=> x y hx hy; change (is_true (N (f x-f y)<=mu*N (x-y))).
    exact: hBound x y hx hy.
  have hFixed x (_ : S x) (hx : psi x=r) : f x=x := (hLevel x hx).2.
  have hCross x y (hx : S x) (hy : S y) (hLow : psi x<r)
      (hHigh : r<=psi y) :
      exists u : XT, S u /\ psi u=r /\ mdist x u+mdist u y=mdist x y.
    exact: (@norm_segment_level_crossing R X N hN S psi r x y
      (@norm_open_ball_convex R X N hN a d) hPsi hx hy hLow hHigh).
  have hG := @metric_threshold_retraction_lipschitz_bound R XT S psi r mu f
    hF hFixed hCross.
  have hOne : 1 <= Order.max mu 1 by rewrite le_max lexx orbT.
  have hPositive : 0 < Order.max mu 1 := lt_le_trans (@ltr01 R) hOne.
  exists S; split; first exact: hS.
  exists (Order.max mu 1); split; first exact: hPositive.
  apply: (@metric_lipschitz_bound_restrict R XT XT S (Domain `&` S)
    g (Order.max mu 1) _ hG).
  by move=> x hx; exact: hx.2.
- have hDa : r<=psi a.
    case: ha=> [hDa|hVa']; first exact: hDa.
    exact: False_rect _ (hVa hVa').
  have hStrict : r<psi a.
    move: hDa; rewrite le_eqVlt=> /orP [/eqP hEqual|hStrict]; last exact: hStrict.
    exfalso; exact: hVa (hLevel a (esym hEqual)).1.
  pose O : set XT := [set x | r<psi x].
  have hOpen : open O := @retraction_strict_superlevel_open R XT psi r hPsi.
  have hO : nbhs (a:XT) O := @open_nbhs_nbhs XT a O (conj hOpen hStrict).
  exists O; split; first exact: hO.
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y [_ hx] [_ hy]; rewrite /g
    (@metric_threshold_retraction_fixed R X psi r f x (ltW hx))
    (@metric_threshold_retraction_fixed R X psi r f y (ltW hy)) mul1r.
  exact: lexx.
Qed.

(** Source for [class_one_threshold_neighbourhood_retraction]:
    g retracts the actual open D union V onto D and is locally
    Lipschitz, completing the retraction part of the separation proof
    of 4.1.29, p. 387, once its level data have been constructed. *)
Theorem class_one_threshold_neighbourhood_retraction (R : realType)
    (X : lmodType R) (N : X -> R) (hN : is_real_norm N)
    (psi : real_norm_metric_space hN -> R^o) (r : R)
    (V : set (real_norm_metric_space hN)) (f : X -> X) :
  continuous psi -> open V -> norm_class_one N N V f ->
  (forall x, psi x=r -> V x /\ f x=x) ->
  (forall x, V x -> psi (f x)=r) ->
  @is_metric_local_lipschitz_neighbourhood_retraction R
    (real_norm_metric_space hN) setT [set x | r<=psi x]
    ([set x | r<=psi x] `|` V) (metric_threshold_retraction R X psi r f).
Proof.
move=> hPsi hV hClass hLevel hRange; split.
- exact: (@metric_threshold_retraction_geometry R (real_norm_metric_space hN)
    psi r V f hPsi hV (fun x hx => (hLevel x hx).1) hRange).
- exact: (@class_one_threshold_retraction_local_lipschitz R X N hN
    psi r V f hPsi hV hClass hLevel).
Qed.
