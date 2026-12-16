(** Menne (2010), proof of Lemma 3.11, p. 385. Apply Federer's
    Hausdorff compactness theorem to the finite offset graphs.
    The limiting relation is a graph, and its Hausdorff bounds
    give simultaneous approximations of the vertices and offsets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls MetricProductBackground EuclideanClosedBallCompact LipschitzFunctionCompact
  TopologicalProductMaps MetricPairDistance.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultilayerCentreCompactness MultilayerOffsetLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetCompactness.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation Z := (@metric_product R X X).

Lemma menne_3_11_offset_product_boundedly_compact : metric_boundedly_compact Z.
Proof.
move=> p r _.
have -> : metric_closed_ball p r =
    (metric_closed_ball p.1 r `*` metric_closed_ball p.2 r : set Z).
  apply/seteqP; split=> q; rewrite /metric_closed_ball /mkset /= metric_product_distanceE ge_max.
  by move/andP.
  by move=> h; apply/andP.
exact: (compact_setX (@euclidean_closed_metric_ball_compact R n p.1 r)
  (@euclidean_closed_metric_ball_compact R n p.2 r)).
Qed.

Lemma menne_3_11_closed_offset_lipschitz_bound (c : R) :
  closed [set pq : metric_product Z Z | c * mdist pq.1.2 pq.2.2 <= mdist pq.1.1 pq.2.1].
Proof.
pose a (pq : metric_product Z Z) : R^o := mdist pq.1.1 pq.2.1.
pose b (pq : metric_product Z Z) : R^o := mdist pq.1.2 pq.2.2.
have pair_continuous (h : Z -> X) (continuous_h : continuous h) :
    continuous (fun pq : metric_product Z Z => (h pq.1,h pq.2)).
  apply: topological_pair_continuous.
  - by move=> pq; exact: continuous_comp (@first_projection_continuous Z Z pq) (continuous_h pq.1).
  - by move=> pq; exact: continuous_comp (@second_projection_continuous Z Z pq) (continuous_h pq.2).
have continuous_a : continuous a.
  move=> p.
  exact: continuous_comp (pair_continuous fst (@first_projection_continuous X X) p)
    (@metric_pair_distance_continuous R X (p.1.1,p.2.1)).
have continuous_b : continuous b.
  move=> p.
  exact: continuous_comp (pair_continuous snd (@second_projection_continuous X X) p)
    (@metric_pair_distance_continuous R X (p.1.2,p.2.2)).
pose gap (pq : metric_product Z Z) : R^o := a pq - c * b pq.
have continuous_gap : continuous gap.
  by move=> p; apply: cvgB (continuous_a p) _; exact: cvgM (cvg_cst c) (continuous_b p).
have -> : [set pq : metric_product Z Z | c * mdist pq.1.2 pq.2.2 <= mdist pq.1.1 pq.2.1] =
    gap @^-1` [set u : R^o | 0 <= u].
  by apply/seteqP; split=> pq; rewrite /gap /a /b /preimage /mkset /= subr_ge0.
exact: (continuous_closedP gap).1 continuous_gap _ (@closed_ge R 0).
Qed.

Theorem menne_3_11_offset_graph_compactness (Q : nat) (L c : R)
    (F_ : nat -> {fset X}) (f_ : nat -> X -> X) :
  0 <= L -> 0 < c -> (forall j, F_ j != fset0) -> (forall j, (#|` F_ j | <= Q)%N) ->
  (forall j x, x \in F_ j -> mdist (0:X) x <= L /\ mdist (0:X) (f_ j x) <= L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> c * mdist (f_ j x) (f_ j y) <= mdist x y) ->
  exists (psi : nat -> nat) (F : {fset X}) (f : X -> X),
    [ /\ (forall j, (psi j < psi j.+1)%N), F != fset0, (#|` F | <= Q)%N &
    forall e, 0 < e -> \forall j \near \oo,
      (forall x, x \in F_ (psi j) -> exists y, y \in F /\
        mdist x y <= e /\ mdist (f_ (psi j) x) (f y) <= e) /\
      (forall y, y \in F -> exists x, x \in F_ (psi j) /\
        mdist y x <= e /\ mdist (f y) (f_ (psi j) x) <= e) ].
Proof.
move=> L0 c0 nonempty cardinal bounds lower.
pose point j (x : X) : Z := (x, f_ j x).
pose G_ j : {fset Z} := [fset point j x | x in F_ j]%fset.
have graph j : [set` G_ j] = [set p : Z | p.1 \in F_ j /\ p.2 = f_ j p.1].
  apply/seteqP; split=> p.
  - by move/imfsetP=> [x Fx ->]; split.
  - move=> [Fx equal]; apply/imfsetP; exists p.1=> //.
    by case: p Fx equal=> x y /= _ ->.
have graph_nonempty j : G_ j != fset0.
  have /fset0Pn [x Fx] := nonempty j.
  apply/fset0Pn; exists (point j x); by apply/imfsetP; exists x.
have graph_card j : (#|` G_ j | <= Q)%N.
  pose indices := mem_fin (fin_finpred (F_ j)).
  have size_F : size (enum_finmem indices) = #|`F_ j|.
    apply/perm_size/uniq_perm; [exact: enum_finmem_uniq | exact: fset_uniq |].
    by move=> x; rewrite enum_finmemE.
  have size_G : (#|`G_ j| <= size (enum_finmem indices))%N.
    exact (@leq_imfset_card imfset_key _ _ (point j) indices).
  by apply: leq_trans size_G _; rewrite size_F; exact: cardinal.
have graph_bound j : [set` G_ j] `<=` @metric_closed_ball R Z ((0:X),(0:X)) L.
  move=> p /imfsetP[x Fx equal]; subst p.
  by rewrite /metric_closed_ball /mkset /= metric_product_distanceE ge_max; apply/andP; exact: bounds.
have [psi [H [inc H0 card_H _ approximate]]] :=
  @menne_3_6_centre_set_compactness R Z ((0:X),(0:X)) L Q G_
    menne_3_11_offset_product_boundedly_compact L0 graph_nonempty graph_card graph_bound.
have graph_lower p q : p \in H -> q \in H -> c * mdist p.2 q.2 <= mdist p.1 q.1.
  move=> Hp Hq.
  pose D := [set pq : metric_product Z Z | c * mdist pq.1.2 pq.2.2 <= mdist pq.1.1 pq.2.1].
  have from_limit e : 0 < e -> \forall j \near \oo,
      forall p, p \in H -> exists q, q \in G_ (psi j) /\ mdist p q <= e.
    by move=> e0; apply: (filterS _ (approximate e e0))=> j h; exact: h.2.
  have on_sequence j u v : u \in G_ (psi j) -> v \in G_ (psi j) -> D (u,v).
    change ([set` G_ (psi j)] u -> [set` G_ (psi j)] v -> D (u,v)).
    by rewrite !graph /D /mkset /=; move=> [Fu ->] [Fv ->]; exact: lower.
  exact (@menne_3_11_closed_pairwise_bound R Z (fun j => [set` G_ (psi j)]) [set` H]
    D (@menne_3_11_closed_offset_lipschitz_bound c) from_limit on_sequence p q Hp Hq).
have [f limit_graph] := @menne_3_11_limit_is_offset_graph R n [set` H] c c0 graph_lower.
pose F : {fset X} := [fset p.1 | p in H]%fset.
have domain : [set` F] = fst @` [set` H].
  apply/seteqP; split=> x; first by move/imfsetP=> [p Hp ->]; exists p.
  by move=> [p Hp equal]; subst x; apply/imfsetP; exists p.
have F0 : F != fset0.
  have /fset0Pn [p Hp] := H0.
  apply/fset0Pn; exists p.1; by apply/imfsetP; exists p.
pose limit_indices := mem_fin (fin_finpred H).
have size_H : size (enum_finmem limit_indices) = #|`H|.
  apply/perm_size/uniq_perm; [exact: enum_finmem_uniq | exact: fset_uniq |].
  by move=> p; rewrite enum_finmemE.
have card_F : (#|`F| <= Q)%N.
  have size_image : (#|`F| <= size (enum_finmem limit_indices))%N.
    exact (@leq_imfset_card imfset_key _ _ fst limit_indices).
  by apply: leq_trans size_image _; rewrite size_H.
exists psi, F, f; split=> // e e0.
apply: (filterS _ (approximate e e0))=> j [from_sequence from_limit].
split.
- move=> x Fx.
  have point_in : point (psi j) x \in G_ (psi j) by apply/imfsetP; exists x.
  have [p [Hp close]] := from_sequence _ point_in.
  have [Fp equal] : [set` F] p.1 /\ f p.1 = p.2.
    have inside : [set` H] p := Hp.
    move: inside; rewrite limit_graph.
    change ((fst @` [set` H]) p.1 /\ f p.1 = p.2 -> [set` F] p.1 /\ f p.1 = p.2).
    by rewrite -domain.
  exists p.1; split; first exact: Fp.
  by move: close; rewrite metric_product_distanceE /= -equal ge_max=> /andP.
- move=> y Fy.
  have point_in : ((y,f y) : Z) \in H.
    change ([set` H] (y,f y)); rewrite limit_graph.
    change ((fst @` [set` H]) y /\ f y = f y).
    by rewrite -domain; split.
  have [p [Hp close]] := from_limit _ point_in.
  have [Fp equal] : p.1 \in F_ (psi j) /\ p.2 = f_ (psi j) p.1.
    have inside : [set` G_ (psi j)] p := Hp.
    by move: inside; rewrite graph.
  exists p.1; split; first exact: Fp.
  by move: close; rewrite metric_product_distanceE /= equal ge_max=> /andP.
Qed.

End MultilayerOffsetCompactness.
