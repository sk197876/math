(** Federer (1969), 4.5.9(16),(17), pp. 483 and 490. The actual
    jump set is countably rectifiable. At almost every jump point
    one exterior unit normal works for all intermediate heights. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanBlockLinearMaps EuclideanBlockCoordinates
    CurrentSpaces
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure
  EuclideanLebesgueDimensions RectifiableSetUP NormalTopSlab
  NormalTopCoefficient SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphHeightSliceGeometry GaussGreenExteriorNormal
  GaussGreenCharacteristicTheorem SubgraphCoreJumpEndpoint.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreJumpTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation H := (@hausdorff_measure R Z j).
Local Notation hm := (@hausdorff_measure_is_measure R Z j).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation i := (@euclidean_first_injection R n 1).
Local Notation hV := (@normal_top_base_interior R n).
Variable f : R_n R n -> R.
Variable T : @current_space R h2 n setT hV n.
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation hF := (let: And3 hn _ _ := hHyp in hn).
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).
Local Notation G := (subgraph_current_region f).
Local Notation Q s := (@subgraph_height_superlevel R n f s).
Local Notation hQ s := (@subgraph_height_superlevel_measurable R n f s hF).
Local Notation Good := [set b : Z | exists u : Z,
  inner_norm (@euclidean_inner_productP R n) u = 1 /\
  (forall s : R, (lo b < s%:E < hi b)%E ->
    @is_gauss_green_exterior_normal R n (Q s) b u) /\
  (forall a : X, p a = b -> (lo b < (h a)%:E < hi b)%E ->
    @is_gauss_green_exterior_normal R (n+1) G a (i u))].

(** Source for [subgraph_core_jump_theorem]: apply 4.5.6(1),(3) to
    the actual characteristic boundary at each good level in the
    proof of Federer 4.5.9(16),(17), p. 490. *)
Local Lemma subgraph_core_jump_theorem :
  is_countably_measure_m_rectifiable H j E /\
  measure_almost_everywhere_on H E Good.
Proof.
apply: (@subgraph_core_jump_cover_of_characteristic_carrier R h2 j f T hHyp).
move=> s hD.
have [eVariation hPhase] := @federer_4_5_6_1_3 R h2 j (Q s) (hQ s) hD.
split; first exact eVariation.
apply: (@measure_almost_everywhere_on_implication R Z H _ _).2.
apply: (measure_almost_everywhere_mono hm _
  ((@measure_almost_everywhere_on_implication R Z H _ _).1 hPhase)).
by move=> x hx hNo; exact: (hx hNo).2.
Qed.

(** Source for [federer_4_5_9_16]: E is countably (H^(n-1), n-1)
    rectifiable, Federer 4.5.9(16), p. 483, proved on p. 490. *)
Theorem federer_4_5_9_16 : is_countably_measure_m_rectifiable H j E.
Proof. exact subgraph_core_jump_theorem.1. Qed.

(** Source for [federer_4_5_9_17]: the common unit exterior normal
    and its horizontal lift at every height strictly between the
    two approximate limits, Federer 4.5.9(17), pp. 483 and 490. *)
Theorem federer_4_5_9_17 : measure_almost_everywhere_on H E Good.
Proof. exact subgraph_core_jump_theorem.2. Qed.
End SubgraphCoreJumpTheorem.
