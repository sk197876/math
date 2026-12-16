(** Menne (2010), proof of Lemma 3.6, p. 382. Use Federer's
    Hausdorff compactness theorem for the relocated centre sets.
    Distinct points of a finite subset of the limit have distinct
    approximants as soon as the Hausdorff distance is small. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions cardinality reals topology sequences lra.
From Federer Require Import MetricClosedBalls FiniteMetricSeparation FlatCompactnessFilters
  CompactSetDistanceProfile CompactProfileNearest CompactBallProfiles
  CompactHausdorffMetric CompactHausdorffBall HausdorffDistanceUP HausdorffDistanceBasic
  HausdorffDistance LipschitzFunctionCompact.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerCentreCompactness.
Variables (R : realType) (X : metricType R) (a : X) (r : R) (Q : nat).
Variable F_ : nat -> {fset X}.
Local Notation H := (compact_hausdorff_space X).

Theorem menne_3_6_centre_set_compactness :
  metric_boundedly_compact X -> 0 <= r ->
  (forall j, F_ j != fset0) -> (forall j, (#|` F_ j | <= Q)%N) ->
  (forall j, [set` F_ j] `<=` metric_closed_ball a r) ->
  exists (phi : nat -> nat) (F : {fset X}),
    [ /\ (forall j, (phi j < phi j.+1)%N), F != fset0, (#|` F | <= Q)%N,
      [set` F] `<=` metric_closed_ball a r &
      forall e, 0 < e -> \forall j \near \oo,
        (forall x, x \in F_ (phi j) -> exists y, y \in F /\ mdist x y <= e) /\
        (forall y, y \in F -> exists x, x \in F_ (phi j) /\ mdist y x <= e) ].
Proof.
move=> bounded_compact r0 nonempty card_F bounded.
have inhabited j : [set` F_ j] !=set0.
  have /fset0Pn [x Fx] := nonempty j; by exists x.
pose centres j : H := exist _ [set` F_ j] (mem_set (conj (finite_compact (finite_fset (F_ j))) (inhabited j))).
have [phi [C [increasing contained converges]]] := @metric_compact_sequence_member R H
  (compact_sets_in_ball a r) centres (@compact_hausdorff_ball_compact R X a r bounded_compact r0) bounded.
have approach e : 0 < e -> \forall j \near \oo,
    (forall x, x \in F_ (phi j) -> exists y, val C y /\ mdist x y <= e) /\
    (forall y, val C y -> exists x, x \in F_ (phi j) /\ mdist y x <= e).
  move=> e0.
  have near_C : nbhs C [set A : H | mdist C A < e].
    apply/(metricType_numDomainType.nbhs_mdistP C); by exists e.
  have near_j : \forall j \near \oo, mdist C (centres (phi j)) < e := converges _ near_C.
  apply: (filterS _ near_j)=> j close.
  have dclose : hausdorff_distance C (centres (phi j)) < e.
    by move: close; rewrite compact_hausdorff_distanceE.
  have [to_F to_C] := (hausdorff_distance_directed_bound (@hausdorff_distance_specification R X)
    C (centres (phi j)) (ltW e0)).1 (ltW dclose).
  split.
  - move=> x Fx; have [y [Cy distance]] := compact_profile_nearest_point C x.
    by exists y; split; [exact: Cy|rewrite distance; exact: to_C x Fx].
  - move=> y Cy; have [x [Fx distance]] := compact_profile_nearest_point (centres (phi j)) y.
    by exists x; split; [exact: Fx|rewrite distance; exact: to_F y Cy].
have size_test (A : {fset X}) : [set` A] `<=` val C -> (#|` A | <= Q)%N.
  move=> A_C.
  have [d [d0 separates]] := @finite_metric_points_separated R X A.
  have radius0 : 0 < d/3 by rewrite divr_gt0 ?ltr0n.
  have [j [_ from_C]] := filter_ex (approach _ radius0).
  have chooser (x : X) : exists y, x \in A -> y \in F_ (phi j) /\ mdist x y <= d/3.
    case: (boolP (x \in A))=> inside.
    - have [y property] := from_C x (A_C x inside); by exists y.
    - exists a; by case.
  have [f property] := choice chooser.
  have injective_on : {in A &, injective f}.
    move=> x y Ax Ay equal; apply/eqP.
    case: (boolP (x == y))=> // different.
    have separation := separates x y Ax Ay different.
    have near_x := (property x Ax).2.
    have near_y := (property y Ay).2.
    have triangle := metric_triangle x (f x) y.
    rewrite -equal (metric_sym y (f x)) in near_y.
    have two_thirds : d/3+d/3 < d.
      have tripled : (d/3)*3 = d by rewrite divfK ?gt_eqF ?ltr0n.
      lra.
    exfalso; lra.
  have image_subset : ([fset f x | x in A] `<=` F_ (phi j))%fset.
    by apply/fsubsetP=> x /imfsetP [y Ay ->]; exact: (property y Ay).1.
  have card_image := fsubset_leq_card image_subset.
  rewrite card_in_imfset in card_image; last exact: injective_on.
  exact: leq_trans card_image (card_F (phi j)).
have finite_C : finite_set (val C).
  apply: contrapT=> infinite_C.
  have [A subset too_many] := infinite_set_fset Q.+1 infinite_C.
  by move: (leq_trans too_many (size_test A subset)); rewrite ltnn.
pose F := fset_set (val C).
have F_C : [set` F] = val C := fset_setK finite_C.
exists phi, F; split=> //.
- apply/fset0Pn; have [x Cx] := (set_valP C).2.
  exists x; by change ([set` F] x); rewrite F_C.
- exact: size_test F (ltac:(by rewrite F_C)).
- by rewrite F_C.
- move=> e e0; have h := approach e e0.
  by rewrite -F_C in h.
Qed.

End MultilayerCentreCompactness.
