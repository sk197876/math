(** MK2, 9.11, eq:dd:selections. Choose the measurable sheets
    of the Lipschitz approximation by Menne (2012), 2.3,
    using its cited decomposition in Menne (2010), 2.5(1).
    Hausdorff zero-measure on the index set is counting measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric HilbertFormCompactness EuclideanLebesgueDimensions MeasureUP MeasureBasic
  PartialFunctionUP PartialMetricLipschitz CountingMeasure.
From Menne2010 Require Import MultiplePoints MatchingMetric LipschitzSheets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximationSheets.
Variables (R : realType) (k l Q : nat).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation I := (nat * nat * nat)%type.
Variable A : set (X k).
Variable f : X k -> MP.

Theorem mk2_9_11_lipschitz_sheet_cover (Lambda : R) :
  measure_measurable L A -> 0 <= Lambda ->
  (forall x y, A x -> A y -> menne_matching_distance (f x) (f y) <= Lambda*mdist x y) ->
  exists F : I -> partial_function (X k) (X l),
    [ /\ (forall i, is_partial_metric_lipschitz_bound (F i) Lambda /\
        measure_measurable L (partial_function_domain (F i))),
      (forall x y, A x -> @counting_measure R _ [set i | partial_function_graph (F i) x y] =
        (menne_multiplicity (f x) y)%:R%:E) &
      forall x y, menne_qvalued_graph A f (x,y) <-> exists i, partial_function_graph (F i) x y ].
Proof.
move=> measurable nonnegative lipschitz.
have [F [sheet counts]] := @menne_2_5_1 R k l Q A f Lambda measurable nonnegative lipschitz.
exists F; split.
- by move=> i; have [bound [domain _]] := sheet i; split.
- exact: counts.
- move=> x y; split; last by move=> [i at_i]; exact: (sheet i).2.2.2 x y at_i.
  move=> [Ax supported].
  apply: contrapT=> none.
  have empty : [set i | partial_function_graph (F i) x y] = set0.
    apply/seteqP; split=> i // at_i; exfalso; apply: none; by exists i.
  have value := counts x y Ax.
  rewrite empty (measure_empty (@counting_measure_is_measure R I)) in value.
  have supported_real : 0 < (menne_multiplicity (f x) y)%:R :> R by rewrite ltr0n.
  by have value_eq := EFin_inj value; move: supported_real; rewrite -value_eq ltxx.
Qed.

End DecayApproximationSheets.
