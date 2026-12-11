(** Federer (1969), 4.5.9, proof of (1), p. 486: the box
    [-r, r]^n x [-c, 0] of SubgraphBoxRegion as a cartesian product
    (4.1.8, p. 362): E^(n+1) restricted to the box is the product of
    E^n restricted (-r, r)^n and E^1 restricted (-c, 0), transported
    from the product domain R^n x R^1 to R^(n+1).  Supporting results
    (supplied proof detail for "use 4.1.26, 4.1.8 to compute S"). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentSpaces
  CurrentCharacteristicDensity EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent OpenEuclideanCharacteristicLocalEquality
  CurrentOpenRestriction CurrentOpenRestrictionIdentity CurrentDomainTransport
  EuclideanCartesianMap CurrentCartesianDomain CurrentCartesianProductSealed
  CurrentCartesianEuclideanCharacteristic ScalarOrientedSegmentInterval
  EuclideanOneCoordinate EuclideanOpenCoordinateBoxUP
  EuclideanOpenBoxMeasurability ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry CharacteristicCurrentNullBoundary
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext MeasureUP
  EuclideanBlockCoordinates RealMetricBackground SubgraphBoxRegion
  SubgraphBoxAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBoxProduct.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation W := (R_n R 1).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NW := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hFullW :=
  (fun (x : W) (_ : True) => norm_full_domain_interior NW x).
Local Notation hFullX :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation AB := (@euclidean_cartesian_set R n 1 setT setT).
Local Notation hAB := (@current_cartesian_domain_open R n 1 (fun _ => True)
  (fun _ => True) hFullZ hFullW).
Variables r c : R.
Hypothesis hr : 0 < r.
Hypothesis hc : 0 < c.

(** Source for [subgraph_box_product_domain]: the product domain R^n x
    R^1 is R^(n+1), the identification behind "E^(n+1) = E^n x E^1"
    in Federer 4.5.9, proof of (1), p. 486 (4.1.8, p. 362).
    Supporting lemma. *)
Lemma subgraph_box_product_domain : AB = (fun _ : X => True).
Proof. by apply/funext => y; apply/propext; split. Qed.

(** Source for [subgraph_open_cube]: the open cube (-r, r)^n, the
    first factor of the box localising Federer 4.5.9, proof of (1),
    p. 486.  Definition (supplied proof detail). *)
Definition subgraph_open_cube : set Z := [set x | forall i, - r < x i < r].

(** Source for [subgraph_open_cube_box]: (-r, r)^n is an open
    coordinate box, Federer 4.5.9, proof of (1), p. 486 (2.6.5).
    Supporting lemma. *)
Lemma subgraph_open_cube_box :
  is_euclidean_open_coordinate_box [ffun => - r] [ffun => r]
    subgraph_open_cube.
Proof.
split=> [i|x]; first by rewrite !ffunE gtrN.
by split=> hx i; rewrite ?ffunE; have := hx i; rewrite ?ffunE.
Qed.

(** Source for [subgraph_open_cube_measurable]: (-r, r)^n is L^n
    measurable, Federer 4.5.9, proof of (1), p. 486.  Supporting
    lemma. *)
Lemma subgraph_open_cube_measurable :
  measure_measurable (@euclidean_lebesgue_measure R n) subgraph_open_cube.
Proof. exact: open_coordinate_box_measurable subgraph_open_cube_box. Qed.

Local Notation Qo := subgraph_open_cube.
Local Notation hQo := subgraph_open_cube_measurable.
Local Notation Io := (@euclidean_one_project R @^-1`
  (`]- c, 0[ : set (real_line_metric R))).
Local Notation hIo := (@scalar_segment_interval_measurable R (- c) 0).
Local Notation a := (subgraph_box_lower n r c).
Local Notation b := (subgraph_box_upper n r).

(** Source for [subgraph_box_product_open]: (-r, r)^n x (-c, 0) is the
    open box with corners (-r, ..., -r, -c) and (r, ..., r, 0), Federer
    4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_box_product_open :
  is_euclidean_open_coordinate_box a b (euclidean_cartesian_set Qo Io).
Proof.
rewrite /subgraph_box_lower /subgraph_box_upper.
split=> [k|y].
  case: (split_ordP k) => j ->.
    by rewrite !euclidean_block_join_left /= !ffunE gtrN.
  by rewrite !euclidean_block_join_right /= !ffunE oppr_lt0.
rewrite /euclidean_cartesian_set /= /euclidean_one_project.
rewrite /euclidean_block_split /= !ffunE in_itv /=.
split=> [[hu ht] k|hk].
  case: (split_ordP k) => j ->.
    by rewrite !euclidean_block_join_left /= !ffunE; have := hu j;
      rewrite ffunE.
  by rewrite !euclidean_block_join_right /= !ffunE (ord1 j).
split; first move=> i; rewrite ?ffunE.
  by have := hk (lshift 1 i); rewrite !euclidean_block_join_left /= !ffunE.
by have := hk (rshift n ord0); rewrite !euclidean_block_join_right /= !ffunE.
Qed.

(** Source for [subgraph_box_product_measurable]: the product (-r, r)^n
    x (-c, 0) is L^(n+1) measurable, Federer 4.5.9, proof of (1),
    p. 486.  Supporting lemma. *)
Lemma subgraph_box_product_measurable :
  measure_measurable (@euclidean_lebesgue_measure R (n + 1))
    (euclidean_cartesian_set Qo Io).
Proof. exact: open_coordinate_box_measurable subgraph_box_product_open. Qed.

Local Notation S := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ Qo hQo).
Local Notation I := (@open_euclidean_characteristic_current R h2 1 setT
  hFullW Io hIo).
Local Notation Product := (@CartesianCurrentProduct.value R h2 n 1 n 1
  setT setT hFullZ hFullW S I).
Local Notation E := (@euclidean_characteristic_current R h2 (n + 1)
  (closed_coordinate_box a b) (@subgraph_box_measurable R n r c)).

(** Source for [subgraph_box_product]: E^(n+1) restricted [-r, r]^n x
    [-c, 0] = (E^n restricted (-r, r)^n) x (E^1 restricted (-c, 0)),
    Federer 4.5.9, proof of (1), p. 486 (4.1.8, p. 362; the closed and
    the open box give the same current by 4.1.23, p. 380).  Supporting
    lemma (supplied proof detail). *)
Lemma subgraph_box_product :
  @current_domain_transport R h2 (n + 1) AB hAB (fun _ => True)
    subgraph_box_product_domain hFullX (n + 1) Product = E.
Proof.
rewrite (@current_cartesian_euclidean_characteristic R h2 n 1 setT setT
  hFullZ hFullW Qo Io hQo hIo subgraph_box_product_measurable).
rewrite current_domain_transport_open_characteristic.
rewrite /open_euclidean_characteristic_current.
rewrite current_open_restriction_identity.
rewrite /euclidean_characteristic_current.
rewrite (Prop_irrelevance subgraph_box_product_measurable
  (open_coordinate_box_measurable subgraph_box_product_open)).
rewrite (proper_coordinate_box_current_closure h2 subgraph_box_product_open).
by congr current_characteristic_density; apply: Prop_irrelevance.
Qed.

End SubgraphBoxProduct.
