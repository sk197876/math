(** Federer (1969), 4.5.9(17) and (5), pp. 490–492. A Borel
    Hausdorff null superset inside the jump set may be removed from
    the endpoint projections without changing their horizontal mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanBlockLinearMaps NormalTopSlab
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
    BorelRegularMeasureUP
  HausdorffMeasure HausdorffClosedCoverAgreement TopologicalBorel
    SubgraphCurrentHead
  SubgraphCoreApproximateOrder GaussGreenExteriorNormal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreJumpBorelException.
Variable R : realType.
Variable j : nat.
Local Notation n := j.+1.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation H := (@hausdorff_measure R [the metricType R of Z] j).
Local Notation hH := (@hausdorff_measure_is_measure R [the metricType R of Z]
  j).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation i := (@euclidean_first_injection R n 1).
Variable f : R_n R n -> R.
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).
Local Notation G := (subgraph_current_region f).
Local Notation Q s := ([set x : Z | s <= f x]).
Local Notation Good := [set b : Z | exists u : Z,
  inner_norm (@euclidean_inner_productP R n) u = 1 /\
  (forall s : R, (lo b < s%:E < hi b)%E ->
    @is_gauss_green_exterior_normal R n (Q s) b u) /\
  (forall a : X, p a = b -> (lo b < (h a)%:E < hi b)%E ->
    @is_gauss_green_exterior_normal R (n+1) G a (i u))].

(** Source for [subgraph_core_jump_borel_exception]: Borel regularity
    of Hausdorff measure, 2.2.3 and 2.10.2, supplies a Borel null
    exceptional subset of E for the endpoint-cylinder proof on p. 491. *)
Lemma subgraph_core_jump_borel_exception :
  measure_almost_everywhere_on H E Good ->
  exists N : set Z, @borel_set Z N /\ N `<=` E /\ H N = 0%E /\
    E `\` N `<=` Good.
Proof.
move=> hGood.
have hr := @hausdorff_measure_borel_regular R [the metricType R of Z] j.
have [B [hEB [hB eH]]] := borel_regular_cover hr (E `\` Good).
exists (E `&` B); split.
- rewrite -[B]setCK -setDE.
  exact: borel_set_difference (@subgraph_core_jump_borel R n f)
    (borel_set_complement hB).
split; first by move=> b [hb _].
split.
- apply: (@measure_null_subset R Z H hH (E `&` B) B).
  - by move=> b [_ hb].
  by rewrite -eH.
move=> b [hb hNot].
apply: contrapT => hn; apply: hNot.
by split; [exact hb|apply: hEB; split].
Qed.
End SubgraphCoreJumpBorelException.
