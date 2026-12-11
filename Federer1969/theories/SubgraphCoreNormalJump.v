(** Federer (1969), 4.5.9(17), p. 490. The normals at the dense
    good levels agree by level-set inclusion. Every intermediate
    level has that normal, which lifts horizontally to the subgraph. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanBlockLinearMaps NormalTopSlab
  EuclideanLebesgueDimensions ExtendedRealOrderTopology
  MeasurableFunctionUP SummableRealFunctionUP SubgraphCurrentHead
  GaussGreenExteriorNormal GaussGreenExteriorNormalUniqueness
  SubgraphCoreVerticalNormal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreNormalJump.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation i := (@euclidean_first_injection R n 1).
Variable f : R_n R n -> R.
Hypothesis hF : is_measure_measurable_function L (real_total_integrand f).
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).
Local Notation G := (subgraph_current_region f).
Local Notation Q s := ([set x : Z | s <= f x]).
Variable B : set R.
Hypothesis hDense : forall a b : R, a < b -> exists s : R,
  B s /\ a < s < b.

(** Source for [subgraph_core_good_level_between]: the dense family
    in Federer 4.5.9(17), p. 490, meets an open interval even when
    one or both approximate endpoints are infinite. *)
Local Lemma subgraph_core_good_level_between (a b : \bar R) :
  (a < b)%E -> exists s : R, B s /\ (a < s%:E < b)%E.
Proof.
move=> hab.
have [r [hr hrb]] := @extended_rationals_order_dense R _ _ hab.
have [t [hrt htb]] := @extended_rationals_order_dense R _ _ hrb.
have hlt : (ratr r : R) < ratr t by move: hrt; rewrite lte_fin.
have [s [hs /andP [hsr hst]]] := @hDense _ _ hlt.
exists s; split; first exact hs.
apply/andP; split.
- apply: lt_trans hr _; by rewrite lte_fin.
apply: lt_trans _ htb; by rewrite lte_fin.
Qed.

(** Source for [subgraph_core_normal_jump_from_good_levels]: the
    pointwise argument of Federer 4.5.9(17), p. 490. Points where
    every dense good level has an exterior normal admit the same
    horizontal normal at all intervening levels and heights. *)
Theorem subgraph_core_normal_jump_from_good_levels (b : Z) :
  E b ->
  (forall r : R, B r -> (lo b < r%:E < hi b)%E ->
    exists u : Z, @is_gauss_green_exterior_normal R n (Q r) b u) ->
  exists u : Z, inner_norm (@euclidean_inner_productP R n) u = 1 /\
    (forall s : R, (lo b < s%:E < hi b)%E ->
      @is_gauss_green_exterior_normal R n (Q s) b u) /\
    (forall a : X, p a = b -> (lo b < (h a)%:E < hi b)%E ->
      @is_gauss_green_exterior_normal R (n+1) G a (i u)).
Proof.
move=> hb hNormals.
have [r [hrB hr]] := subgraph_core_good_level_between hb.
have [u hu] := hNormals r hrB hr.
have hNormal (s : R) : B s -> (lo b < s%:E < hi b)%E ->
    @is_gauss_green_exterior_normal R n (Q s) b u.
  move=> hsB hs; have [v hv] := hNormals s hsB hs.
  have e : v = u.
    case: (leP r s)=> hrs.
    - have hSub : Q s `<=` Q r by move=> x hx; exact: le_trans hrs hx.
      exact: gauss_green_nested_exterior_normal_unique hSub hv hu.
    have hSub : Q r `<=` Q s by move=> x hx; exact: le_trans (ltW hrs) hx.
    exact: esym (gauss_green_nested_exterior_normal_unique hSub hu hv).
  by rewrite -e.
have bracket (s : R) : (lo b < s%:E < hi b)%E ->
    exists (l t : R), [ /\ l < s < t,
      @is_gauss_green_exterior_normal R n (Q l) b u &
      @is_gauss_green_exterior_normal R n (Q t) b u ].
  move=> /andP [hLs hUs].
  have [l [hlB /andP [hl1 hl2]]] := subgraph_core_good_level_between hLs.
  have [t [htB /andP [ht1 ht2]]] := subgraph_core_good_level_between hUs.
  exists l, t; constructor.
  - by apply/andP; split; [move: hl2|move: ht1]; rewrite lte_fin.
  - by apply: hNormal hlB _; apply/andP; split; [exact hl1|exact: lt_trans hl2
    hUs].
  by apply: hNormal htB _; apply/andP; split; [exact: lt_trans hLs ht1|exact
    ht2].
exists u; split; first exact hu.1.
split.
- move=> s hs; have [l [t [/andP [hl ht] hnl hnt]]] := bracket s hs.
  have hTS : Q t `<=` Q s by move=> x hx; exact: le_trans (ltW ht) hx.
  have hSL : Q s `<=` Q l by move=> x hx; exact: le_trans (ltW hl) hx.
  exact: gauss_green_exterior_normal_nested hTS hSL hnt hnl.
move=> a ha hA.
have [l [t [hLt hnl hnt]]] := bracket (h a) hA.
apply: (@subgraph_core_vertical_normal R n f hF a u l t hLt);
  by rewrite ha.
Qed.
End SubgraphCoreNormalJump.
