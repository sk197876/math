(** Federer (1969), 4.1.29, p. 387: the retraction is the
    identity on D={psi>=r} and is the level retraction off D.
    These laws expose that literal glued map and its sharp
    distance estimate. The segment-crossing hypothesis in the
    final supporting lemma is supplied by the intermediate
    value theorem in the Euclidean separation application. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import LipschitzUP EuclideanSubmanifoldUP
  LipschitzNeighbourhoodRetractUP SuperlevelSeparationGeometry
  MetricSegmentGlueEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [metric_threshold_retraction]: the displayed
    glued map g in 4.1.29, p. 387. Values outside its eventual
    neighbourhood are immaterial; the definition is total. *)
Definition metric_threshold_retraction (R : realType)
    (X : Type) (psi : X -> R) (r : R) (f : X -> X) : X -> X :=
  fun x => if r <= psi x then x else f x.

(** Source for [metric_threshold_retraction_fixed]: g is the
    identity on the original superlevel D, 4.1.29, p. 387. *)
Lemma metric_threshold_retraction_fixed (R : realType)
    (X : Type) (psi : X -> R) (r : R) (f : X -> X) x :
  r <= psi x -> metric_threshold_retraction psi r f x = x.
Proof. by move=> hx; rewrite /metric_threshold_retraction hx. Qed.

(** Source for [metric_threshold_retraction_off]: off D the
    map is the chosen level retraction, 4.1.29, p. 387. *)
Lemma metric_threshold_retraction_off (R : realType)
    (X : Type) (psi : X -> R) (r : R) (f : X -> X) x :
  psi x < r -> metric_threshold_retraction psi r f x = f x.
Proof. by move=> hx; rewrite /metric_threshold_retraction (lt_geF hx). Qed.

(** Source for [metric_threshold_retraction_geometry]: the
    map g retracts D union V onto D, 4.1.29, p. 387.
    The level lies in V and the level retraction has its
    actual image there; no compactness of D is assumed. *)
Theorem metric_threshold_retraction_geometry (R : realType)
    (X : metricType R) (psi : X -> R^o) (r : R)
    (V : set X) (f : X -> X) :
  continuous psi -> open V ->
  (forall x, psi x = r -> V x) ->
  (forall x, V x -> psi (f x) = r) ->
  @is_metric_neighbourhood_retraction_geometry R X setT
    [set x | r <= psi x] ([set x | r <= psi x] `|` V)
    (metric_threshold_retraction psi r f).
Proof.
move=> hPsi hV hLevel hRange.
constructor.
- exists ([set x | r <= psi x] `|` V); split.
  + exact: (@retraction_superlevel_neighbourhood_open
      R X psi r V hPsi hV hLevel).
  + apply: funext=> x; apply: propext; by split=> [hx|[_ hx]].
- by move=> x hx; left.
- move=> x hx; rewrite /metric_threshold_retraction.
  case hD: (r <= psi x); first exact: hD.
  have hxV : V x.
    case: hx=> [hxD|hxV]; last exact: hxV.
    change (is_true (r <= psi x)) in hxD.
    by rewrite hD in hxD.
  change (is_true (r <= psi (f x))).
  by rewrite (@hRange x hxV) lexx.
- move=> x hx; exact: metric_threshold_retraction_fixed hx.
Qed.

(** Source for [metric_threshold_retraction_lipschitz_bound]:
    the coefficient sup{mu,1} in 4.1.29, p. 387. This
    supporting form applies on any set S where the level
    crossing stays in S and splits distance exactly. *)
Theorem metric_threshold_retraction_lipschitz_bound (R : realType)
    (X : metricType R) (S : set X) (psi : X -> R)
    (r mu : R) (f : X -> X) :
  @is_metric_lipschitz_bound R X X S f mu ->
  (forall u, S u -> psi u = r -> f u = u) ->
  (forall a b, S a -> S b -> psi a < r -> r <= psi b ->
    exists u, S u /\ psi u = r /\
      mdist a u + mdist u b = mdist a b) ->
  @is_metric_lipschitz_bound R X X S
    (metric_threshold_retraction psi r f) (Order.max mu 1).
Proof.
move=> [hMu hBound] hFixed hCross.
have hMuMax : mu <= Order.max mu 1 by rewrite le_max lexx.
have hOneMax : 1 <= Order.max mu 1 by rewrite le_max lexx orbT.
have hNonnegative : 0 <= Order.max mu 1 := le_trans ler01 hOneMax.
have hCrossBound a b (ha : S a) (hb : S b)
    (hLow : psi a < r) (hHigh : r <= psi b) :
    mdist (f a) b <= Order.max mu 1 * mdist a b.
  have [u [hu [hLevel hSplit]]] := @hCross a b ha hb hLow hHigh.
  apply: (@metric_segment_glue_estimate R X f a u b mu _ hSplit).
  have h := @hBound a u ha hu.
  by rewrite (@hFixed u hu hLevel) in h.
split; first exact: hNonnegative.
move=> a b ha hb; rewrite /metric_threshold_retraction.
case hA: (r <= psi a); case hB: (r <= psi b).
- have h := ler_wpM2r (mdist_ge0 a b) hOneMax.
  by rewrite mul1r in h.
- have hLow : psi b < r by rewrite ltNge hB.
  rewrite (metric_sym a (f b)) (metric_sym a b).
  exact: (@hCrossBound b a hb ha hLow hA).
- have hLow : psi a < r by rewrite ltNge hA.
  exact: (@hCrossBound a b ha hb hLow hB).
- apply: le_trans (@hBound a b ha hb) _.
  exact: (ler_wpM2r (mdist_ge0 a b) hMuMax).
Qed.

Arguments metric_threshold_retraction R X psi r f x : clear implicits.
