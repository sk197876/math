(** Federer (1969), 4.5.9 (12) and (13), p. 489. The actual
    local slice of S by the last coordinate. Transport degree d+1
    to the decomposition expected by the local slice of 4.3.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportIdentity
  NormalCurrentsUP NormalCurrentSmoothContraction IntegralCurrentLocalClasses
  FlatCurrentsUP MapSliceImage MapSliceLocalFlat NormalTopSlabForm
  NormalTopCoefficient SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphSmoothingMassEndpoint SubgraphNormalTopInputs
  SubgraphHeightSliceMap SubgraphSliceVerticalCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphHeightSliceCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation h := (@subgraph_height_map R n).
Local Notation hLocal := (@subgraph_height_map_local_lipschitz R n).
Local Notation tr a b := (@current_degree_transport R h2 N setT hU a b).
Local Notation hyp f T := (@subgraph_current_hypotheses R h2 n T f).

(** Source for [subgraph_boundary_height_current]: the signed
    subgraph boundary of Federer 4.5.9, p. 482, viewed in degree
    d+1 for the height slice of 4.5.9 (12), p. 489. *)
Definition subgraph_boundary_height_current (f : Z -> R) : C (d + 1) :=
  tr n (d + 1)%N (esym (addn1 d)) (S f).

(** Source for [subgraph_boundary_height_current_roundtrip]: the
    choice of degree equality proofs for the same current in
    Federer 4.5.9 (12), p. 489, has no effect on its contraction. *)
Lemma subgraph_boundary_height_current_roundtrip (f : Z -> R) :
  tr (d + 1)%N (1 + d)%N (addnC d 1) (subgraph_boundary_height_current f) = S f.
Proof. exact: current_degree_transport_roundtrip. Qed.

(** Source for [subgraph_boundary_height_normal]: the application
    of 4.3.2(2) in the proof of 4.5.9 (13), p. 489, uses S locally
    normal. This also follows from (4) and the inclusion in 4.1.24. *)
Lemma subgraph_boundary_height_normal (f : Z -> R) (T : CB) :
  hyp f T -> @is_locally_normal_current R h2 N setT hU (d + 1)
    (subgraph_boundary_height_current f).
Proof.
move=> hHyp; have [hS _] := @subgraph_normal_top_inputs R h2 d f T hHyp.
exact: (@locally_normal_current_degree_transport R h2 N setT hU
  n (d + 1) (esym (addn1 d)) (S f) hS).
Qed.

(** Source for [subgraph_boundary_height_flat]: the local flatness
    required to take the height slice of the signed subgraph
    boundary in Federer 4.5.9 (12), p. 489, follows from (4). *)
Lemma subgraph_boundary_height_flat (f : Z -> R) (T : CB) :
  hyp f T -> @is_locally_flat_current R h2 N (d + 1) setT hU
    (subgraph_boundary_height_current f).
Proof.
move=> hHyp.
have hI := @federer_4_5_9_4 R h2 n f T hHyp.
have hF := locally_integral_flat_current_is_locally_flat
  (locally_rectifiable_current_is_integral_flat
    (locally_integral_current_is_rectifiable hI)).
move=> beta; rewrite /subgraph_boundary_height_current
  -subgraph_cutoff_degree_transport.
exact: (@map_slice_flat_degree_transport R h2 N setT hU
  n (d + 1) (esym (addn1 d)) _ (hF beta)).
Qed.

(** Source for [subgraph_boundary_height_slice]: the actual height
    slices in Federer 4.5.9 (12) and (13), p. 489, obtained from
    the local slice of 4.3.1, p. 437. *)
Definition subgraph_boundary_height_slice (f : Z -> R) (T : CB)
    (hHyp : hyp f T) (y : Y) : C d :=
  @map_slice_local R h2 N 1 d setT hU h hLocal
    (subgraph_boundary_height_current f)
    (@subgraph_boundary_height_flat f T hHyp) y.

End SubgraphHeightSliceCurrent.
