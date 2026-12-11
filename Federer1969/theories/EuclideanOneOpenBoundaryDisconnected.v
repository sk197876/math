(** Federer (1969), 4.1.31, pp. 391–392:
    the one-dimensional Gauss–Green endpoint
    has no nonempty bounded open set
    with connected boundary. This elementary
    boundary fact needs neither a class-one
    boundary nor connectedness of the open
    set. Reuse the arbitrary-open ray-exit
    law of 3.3.19, p. 303. *)
From mathcomp Require Import ring all_boot all_order all_algebra boolp
  functions classical_sets reals topology normed_module lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm InnerMetric RealMetricBackground CoveringFamilyUP
  EuclideanCoordinateMetric EuclideanCoordinateTopology UnitAffineLineBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_one_bounded_open_boundary_not_connected]:
    the n=1 endpoint of the original
    bounded-open connected-boundary hypotheses in
    4.1.31, pp. 391–392. The two
    actual boundary exits have coordinates on
    opposite sides of an original interior
    point. A connected boundary would contain
    that point by the real interval criterion. *)
Theorem euclidean_one_bounded_open_boundary_not_connected
    (R:realType)
    (A:set (inner_metric_space (@euclidean_inner_productP R 1))) :
  open A -> metric_set_bounded A -> A !=set0 ->
  ~connected (closure A `\` interior A).
Proof.
move=>hOpen hBound [a ha] hConnected.
pose X:=inner_metric_space (@euclidean_inner_productP R 1).
pose u:=@coordinate_basis R 1 ord0.
pose NX:=inner_norm (@euclidean_inner_productP R 1).
have hUnit:NX u= 1:=@euclidean_coordinate_unit_norm R 1 ord0.
have hNegativeUnit:NX (-u)= 1 by rewrite /NX inner_normN; exact hUnit.
have hStart:A (a+0*:u) by rewrite scale0r addr0.
have hNegativeStart:A (a+0*:(-u)) by rewrite scale0r addr0.
have [s [hS [hLeftClosure hLeftOutside]]]:=
  @unit_affine_line_upper_boundary_exit R 1 a (-u) A 0
    hNegativeUnit hOpen hBound hNegativeStart.
have [t [hT [hRightClosure hRightOutside]]]:=
  @unit_affine_line_upper_boundary_exit R 1 a u A 0
    hUnit hOpen hBound hStart.
pose left:=a+s*:(-u).
pose right:=a+t*:u.
pose B:=closure A `\` interior A.
have hLeft:B left.
  split;first exact:hLeftClosure.
  move=>hInterior;apply:hLeftOutside;exact:interior_subset hInterior.
have hRight:B right.
  split;first exact:hRightClosure.
  move=>hInterior;apply:hRightOutside;exact:interior_subset hInterior.
pose f:=fun x:X=>(x ord0:R^o).
have hF:continuous f:=@euclidean_coordinate_continuous R 1 ord0.
have hImage:connected (f @` B):=
  connected_continuous_connected hConnected (continuous_subspaceT hF).
have hInterval:=(proj1 (connected_intervalP _)) hImage.
have hLeftImage:(f @` B) (f left) by exists left.
have hRightImage:(f @` B) (f right) by exists right.
have hLeftCoordinate:f left=f a-s.
  rewrite /f /left /u /coordinate_basis !ffunE eqxx /=.
  change (a ord0+s*(-1)=a ord0-s); by rewrite mulrN1.
have hRightCoordinate:f right=f a+t.
  rewrite /f /right /u /coordinate_basis !ffunE eqxx /=.
  change (a ord0+t*1=a ord0+t); by rewrite mulr1.
have hOrder:f left<=f a<=f right.
  rewrite hLeftCoordinate hRightCoordinate.
  change (is_true (a ord0-s<=a ord0<=a ord0+t)); apply/andP; split; lra.
have [x hx hValue]:=hInterval (f left) (f right)
  hLeftImage hRightImage (f a) hOrder.
have hSame:x=a.
  apply/ffunP=>i;rewrite (ord1 i);exact:hValue.
apply:hx.2;rewrite hSame.
exact:open_nbhs_nbhs (conj hOpen ha).
Qed.
