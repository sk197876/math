(** Menne (2012), proof of Lemma 5.7(8), pp. 32–33.
    Transport comparison points along the fibres of P to prove
    the sqrt(2)-Lipschitz bound for the vertical distance d. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom CoveringFamilyUP MetricSetDistanceUP MetricSetDistanceBasic MetricSetDistanceConstruction
  LipschitzUP RealMetricBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDistance.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (m+k))).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R k)).
Variables (p : Hom (R_n R (m+k)) (R_n R m)) (q : Hom (R_n R (m+k)) (R_n R k)).
Variables (base : set Y) (C P : set X) (d : X -> R).
Local Notation A x := [set (q z : Z) | z in P `&` [set z : X | p z = p x]].
Hypothesis squares : forall x y : X,
  (mdist x y)^+2 = (mdist (p x : Y) (p y))^+2 + (mdist (q x : Z) (q y))^+2.
Hypothesis projects : forall x, C x -> base (p x).
Hypothesis transport : forall z : X, P z -> forall y : Y, base y ->
  exists w : X, P w /\ p w = y /\ mdist (q w : Z) (q z) <= mdist y (p z : Y).
Hypothesis d_law : forall x, C x -> exists distance : Z -> R,
  is_metric_set_distance (A x) distance /\ d x = distance (q x).

(** The norm bound for the two orthogonal components of a displacement. *)
Lemma menne2012_5_7_orthogonal_distance_sum (x y : X) :
  mdist (p x : Y) (p y) + mdist (q x : Z) (q y) <= Num.sqrt 2 * mdist x y.
Proof.
pose a := mdist (p x : Y) (p y).
pose b := mdist (q x : Z) (q y).
have a0 : 0 <= a := mdist_ge0 _ _.
have b0 : 0 <= b := mdist_ge0 _ _.
have nonnegative : 0 <= Num.sqrt 2 * mdist x y by rewrite mulr_ge0 ?sqrtr_ge0 ?mdist_ge0.
rewrite /a /b in a0 b0; fold a b.
rewrite -(ler_sqr (addr_ge0 a0 b0) nonnegative) exprMn sqr_sqrtr ?ler0n // squares -/a -/b.
have h := sqr_ge0 (a-b).
nra.
Qed.

(** The distance in 5.7(8) takes the infimum of transverse distances
    within the given projection fibre. It is Lipschitz on the cylinder. *)
Theorem menne2012_5_7_8_distance_lipschitz :
  @is_metric_lipschitz_bound R X (real_line_metric R) C d (Num.sqrt 2).
Proof.
have bound x1 x2 : C x1 -> C x2 -> d x1 - Num.sqrt 2 * mdist x1 x2 <= d x2.
  move=> C1 C2.
  have [d1 [d1_law d1_at]] := @d_law x1 C1.
  have [d2 [d2_law d2_at]] := @d_law x2 C2.
  rewrite d2_at; apply: (@metric_set_distance_greatest R Z _ d2 d2_law)=> w2.
  move=> [z2 [P2 p2] <-].
  have [z1 [P1 [p1 moved]]] := @transport z2 P2 (p x1) (@projects x1 C1).
  have candidate : (A x1) (q z1) by exists z1.
  have h := @metric_set_distance_lower R Z _ d1 d1_law (q x1) (q z1) candidate.
  rewrite -d1_at in h.
  rewrite lerBlDr.
  apply: le_trans h _.
  apply: le_trans (metric_triangle (q x1 : Z) (q x2) (q z1)) _.
  have between := metric_triangle (q x2 : Z) (q z2) (q z1).
  have moved' : mdist (q z2 : Z) (q z1) <= mdist (p x1 : Y) (p x2).
    by rewrite metric_sym -p2.
  have combined := lerD (lexx (mdist (q x1 : Z) (q x2))) (le_trans between (lerD (lexx _) moved')).
  apply: le_trans combined _.
  have hsum := menne2012_5_7_orthogonal_distance_sum x1 x2.
  lra.
split; first exact: sqrtr_ge0.
move=> x1 x2 C1 C2.
rewrite real_line_metric_distanceE; apply/ler_normlP; split.
- rewrite opprB (metric_sym x1 x2) lerBlDr [in leRHS]addrC.
  by have := @bound x2 x1 C2 C1; rewrite lerBlDr.
- rewrite lerBlDr [in leRHS]addrC.
  by have := @bound x1 x2 C1 C2; rewrite lerBlDr.
Qed.

End ComparisonDistance.

Section FibreDistanceExists.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (m+k))).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R k)).
Variables (p : Hom (R_n R (m+k)) (R_n R m)) (q : Hom (R_n R (m+k)) (R_n R k)).
Variables (base : set Y) (C P : set X).
Local Notation A x := [set (q z : Z) | z in P `&` [set z : X | p z = p x]].

Theorem menne2012_5_7_8_distance_exists :
  (forall x y : X, (mdist x y)^+2 =
    (mdist (p x : Y) (p y))^+2 + (mdist (q x : Z) (q y))^+2) ->
  (forall x, C x -> base (p x)) ->
  (forall z : X, P z -> forall y : Y, base y ->
    exists w : X, P w /\ p w = y /\ mdist (q w : Z) (q z) <= mdist y (p z : Y)) ->
  (exists z, P z) ->
  exists d : X -> real_line_metric R,
    (forall x, C x -> exists distance : Z -> R,
      is_metric_set_distance (A x) distance /\ d x = distance (q x)) /\
    (forall x, C x -> 0 <= d x) /\
    @is_metric_lipschitz_bound R X (real_line_metric R) C d (Num.sqrt 2).
Proof.
move=> squares projects transport [z Pz].
have choose_distances x : exists v : Z -> R, C x -> is_metric_set_distance (A x) v.
  case: (pselect (C x))=> [Cx|not_C]; last by exists (fun _ => 0)=> /not_C.
  have [w [wP [wp _]]] := @transport z Pz (p x) (@projects x Cx).
  have nonempty : exists b, (A x) b by exists (q w); exists w.
  have [v hv] := metric_set_distance_exists (A := A x) nonempty.
  by exists v.
have [v hv] := choice choose_distances.
pose d x := (v x (q x) : real_line_metric R).
have d_law x : C x -> exists distance : Z -> R,
    is_metric_set_distance (A x) distance /\ d x = distance (q x).
  move=> Cx; exists (v x); split; last by [].
  exact: (@hv x Cx).
exists d; split; first exact: d_law.
split.
- by move=> x Cx; exact: (metric_set_distance_nonnegative (@hv x Cx) (q x)).
- exact: (@menne2012_5_7_8_distance_lipschitz R m k p q base C P d squares projects transport d_law).
Qed.

End FibreDistanceExists.
