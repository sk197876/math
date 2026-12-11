(** Federer (1969), 4.5.9(5), pp. 491–492. The endpoint set and
    the projection of either finite endpoint over a Borel set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp cardinality
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground RealLineSeparability EuclideanLebesgueHaar
  EuclideanOneCoordinate EuclideanBlockCoordinates TopologicalProductMaps
  CountableOpenBaseUP SeparableMetricBaseSealed NormalTopSlab
  TopologicalBorel BorelFunctionUP BorelFunctionBasic BorelProductMaps
  ExtendedRealOrderTopology ExtendedFiniteProjectionBorel
  SubgraphCurrentHead SubgraphCurrentBorel SubgraphCurrentMeanBorel
  SubgraphGraphMap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointProjectionSet.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation W := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation g := (@subgraph_graph_map R n).
Variable f : R_n R n -> R.
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).
Local Notation C := (subgraph_current_core f).

(** Source for [subgraph_core_endpoint_set]: the set D of both
    finite vertical endpoints in Federer 4.5.9(5), p. 491. *)
Definition subgraph_core_endpoint_set : set X :=
  [set y : X | (h y)%:E = lo (p y) \/ (h y)%:E = hi (p y)].

Local Notation D := subgraph_core_endpoint_set.

(** Source for [subgraph_core_endpoint_borel_graph_map]: the finite
    height graph used in the projection on p. 492 is Borel when the
    underlying height is Borel. *)
Local Lemma subgraph_core_endpoint_borel_graph_map
    (u : Z -> real_line_metric R) :
  is_borel_function u -> is_borel_function (g u : Z -> X).
Proof.
move=> hu.
have [U hU] := euclidean_countable_open_base R n.
have [B [hCount hDense]] := real_line_countable_dense R.
pose Y := [the metricType R of real_line_metric R].
pose V := @SeparableMetricBase.value R Y B hCount hDense.
have hV := @SeparableMetricBase.laws R Y B hCount hDense.
have hPair := @borel_pair_function Z Z (real_line_metric R) id u U V
  hU hV (@identity_borel_function Z) hu.
pose join (z : Z * real_line_metric R) : X :=
  euclidean_block_join (z.1, euclidean_one_embed z.2).
have hj : continuous join.
  pose pair (z : Z * real_line_metric R) : Z * W :=
    (z.1, euclidean_one_embed z.2).
  have hp : continuous pair.
    apply: topological_pair_continuous.
    - exact: first_projection_continuous.
    move=> z; exact: continuous_comp (@second_projection_continuous Z _ z)
      (@euclidean_one_embed_continuous R z.2).
  move=> z; exact: continuous_comp (hp z)
    (@euclidean_block_join_continuous R n 1 (pair z)).
exact: (borel_function_composition hPair (continuous_borel_function hj)).
Qed.

(** Source for [subgraph_core_endpoint_projection_borel]: the
    p-image of the finite endpoint set restricted to a Borel set
    is Borel. Each finite endpoint contributes its own Borel graph
    inverse image to the projection in Federer 4.5.9(5), p. 492. *)
Lemma subgraph_core_endpoint_projection_borel (U : set X) :
  borel_set U -> @borel_set Z (p @` (D `&` U)).
Proof.
move=> hU.
pose graphs (a : Z -> extended_real_line R) :=
  [set z : Z | a z \is a fin_num] `&` (g (fun z => fine (a z)) @^-1` U).
have hb a : is_borel_function a -> borel_set (graphs a).
  move=> ha; apply: subgraph_current_borel_intersection.
  - exact: (@borel_function_preimage Z (extended_real_line R) a ha
      [set y : extended_real_line R | y \is a fin_num]
      (@extended_finite_value_region_borel R)).
  apply: borel_function_preimage _ hU.
  apply: subgraph_core_endpoint_borel_graph_map.
  exact: borel_function_composition ha (@extended_finite_projection_borel R).
have hGraph a (z : Z) : graphs a z <->
    exists y : X, U y /\ p y = z /\ (h y)%:E = a z.
  split.
  - move=> [hFin hGraph].
    exists (g (fun x => fine (a x)) z); split; first exact hGraph.
    by rewrite subgraph_graph_projection subgraph_graph_height fineK.
  move=> [y [hy [<- he]]].
  have hh : h y = fine (a (p y)) by rewrite -he.
  split.
  - change (is_true (a (p y) \is a fin_num)).
    by rewrite -he fin_numE.
  change (U (g (fun x => fine (a x)) (p y))).
  by rewrite /subgraph_graph_map -hh subgraph_join_split.
have -> : p @` (D `&` U) = graphs lo `|` graphs hi.
  apply/seteqP; split=> z.
  - move=> [y [[hlo|hhi] hy] <-]; [left|right];
      apply/hGraph; by exists y.
  move=> [hz|hz]; move/hGraph: hz=> [y [hy [hp hh]]]; exists y=> //.
  - split=> //; left; by rewrite hp.
  split=> //; right; by rewrite hp.
exact: subgraph_current_borel_union
  (hb lo (@subgraph_current_lower_borel R n f))
  (hb hi (@subgraph_current_upper_borel R n f)).
Qed.

(** Source for [subgraph_core_endpoint_off_jump_projection]: the
    projection is one-to-one on C over the complement of E, and
    its point in U is necessarily an endpoint. This is the fibre
    identity used in Federer 4.5.9(5), p. 492. *)
Lemma subgraph_core_endpoint_off_jump_projection (U : set X) (N : set Z) :
  N `<=` E ->
  (C `&` U) `\` (p @^-1` E) =
  (C `&` (p @^-1` ((p @` (D `&` U)) `\` N))) `\` (p @^-1` E).
Proof.
move=> hN; apply/seteqP; split=> y.
- move=> [[hy hU] hE].
  have he : lo (p y) = (h y)%:E.
    apply/le_anti/andP; split; first exact hy.1.
    have hRev : (hi (p y) <= lo (p y))%E.
      rewrite leNgt; apply/negP; exact hE.
    exact: le_trans hy.2 hRev.
  split; last exact hE.
  split; first exact hy.
  split; first by exists y; split=> //; left.
  exact: (fun hn => hE (hN _ hn)).
move=> [[hy [[z [hD hz] hp] _]] hE].
have hRev : (hi (p y) <= lo (p y))%E by rewrite leNgt; apply/negP.
have hEq : (h y)%:E = (h z)%:E.
  case: hD=> e; rewrite e hp; apply/le_anti/andP; split.
  - exact: le_trans hy.2 hRev.
  - exact hy.1.
  - exact hy.2.
  exact: le_trans hRev hy.1.
have e : y = z.
  rewrite -{1}(subgraph_join_split y) -{1}(subgraph_join_split z).
  by rewrite hp (EFin_inj hEq).
by rewrite -e in hz; split.
Qed.
End SubgraphCoreEndpointProjectionSet.
