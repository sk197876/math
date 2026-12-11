(** Federer (1969), 4.1.31, p.390:
    the printed current has exactly the
    closed horizontal unit segment as support.
    The transverse product detects every interior
    point; the endpoint corrections have support
    only at the original two endpoints. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import FiniteCoordinates Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric InnerNormTopologyAdapters HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps ExteriorPowers
  EuclideanCartesianMap CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry CurrentSupportExtensionality CurrentSupportLinearUnion
  CurrentSupportNegate CurrentWholeSupportClosed CurrentCompactBoundarySmooth
  CurrentJoinDomain CurrentJoinSourceCompact CurrentAmbientCartesianProduct
  CurrentAmbientCartesianSupport PointMultivectorCurrentSealed PointMultivectorCurrentSupport
  PointOneCurrent PointOneBoundarySupport ScalarUnitSegmentSupport RealMetricBackground
  RealOpenIntervals RealIntervalClosureEndpoints
  PlanarNonflatGeometry PlanarNonflatCoordinates PlanarNonflatCurrentUP PlanarNonflatProductFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PlanarNonflatCurrentSupport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation Full := (fun d => fun _ : R_n R d => True).
Local Notation hFull := (fun d (x : R_n R d) (_ : True) => norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation e1 := (@planar_nonflat_first_vector R).
Local Notation e2 := (@planar_nonflat_second_vector R).
Local Notation S := (@current_join_time_segment R h2).
Local Notation Q := (@point_one_current R h2).
Local Notation BQ := (@current_boundary R h2 1%N 0%N (Full 1%N) (hFull 1%N) Q).
Local Notation Product := (fun i j => @current_ambient_cartesian_product R h2 1%N 1%N i j).
Local Notation P := (Product 1%N 1%N S Q).
Local Notation K := (Product 1%N 0%N S BQ).
Local Notation A := (@PointMultivectorCurrent.value R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) e1 Logic.I (exterior_first_inclusion (R_n R 2%N) e2)).
Local Notation B := (@PointMultivectorCurrent.value R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) 0 Logic.I (exterior_first_inclusion (R_n R 2%N) e2)).
Local Notation support := (fun j => @current_support R h2 2%N (Full 2%N) (hFull 2%N) j).
Variable T : @current_space R h2 2%N (Full 2%N) (hFull 2%N) 1%N.
Hypothesis hT : @is_planar_nonflat_current R h2 T.

(** Source for [planar_nonflat_product_support]: the
    original product primitive has exactly the
    literal closed horizontal unit segment as support.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_product_support :
  support 2%N P=@planar_nonflat_unit_segment R.
Proof.
etransitivity; first exact (@current_ambient_cartesian_support R h2 1%N 1%N
  1%N 1%N S Q).
rewrite (@scalar_unit_segment_support R h2) (@point_one_current_support R h2).
apply: funext=> x; apply: propext.
change ((0<=@euclidean_one_project R (@euclidean_first_block_map R 1%N 1%N x)<=1) /\
  @euclidean_last_block_map R 1%N 1%N x=0 <->
  (0<=x ord0<=1) /\ x ord_max=0).
by rewrite planar_nonflat_first_block_coordinate planar_nonflat_last_block_zero.
Qed.

(** Source for [planar_nonflat_current_support_upper]:
    the negative boundary has support inside
    that original product support.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_support_upper :
  support 1%N T `<=` @planar_nonflat_unit_segment R.
Proof.
rewrite (@planar_nonflat_current_product_boundary R h2 T hT) current_support_negate.
move=> x hx; rewrite -planar_nonflat_product_support.
exact: (@current_boundary_support_subset R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) P x hx).
Qed.

(** Source for [planar_nonflat_current_compact]: the
    actual planar current is compactly supported,
    without a mass or flatness premise.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_compact :
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 2%N)))
    (support 1%N T).
Proof.
rewrite (@planar_nonflat_current_product_boundary R h2 T hT) current_support_negate.
apply: current_compact_boundary_compact.
exact: (@current_ambient_cartesian_product_compact R h2 1%N 1%N 1%N 1%N S Q
  (@current_join_time_segment_compact R h2) (@point_one_current_compact R h2)).
Qed.

(** Source for [planar_nonflat_current_interior_support]:
    endpoint corrections cannot cancel the transverse
    product at any original interior parameter.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_interior_support (t : R) :
  0<t -> t<1 -> support 1%N T (@planar_nonflat_axis_point R t).
Proof.
move=> ht0 ht1.
have hK : support 1%N K (@planar_nonflat_axis_point R t).
  cbv beta.
  rewrite (@current_ambient_cartesian_support R h2 1%N 1%N 1%N 0%N S BQ)
    (@scalar_unit_segment_support R h2) (@point_one_current_boundary_support R h2).
  change ((0<=@euclidean_one_project R
    (@euclidean_first_block_map R 1%N 1%N (@planar_nonflat_axis_point R t))<=1) /\
    @euclidean_last_block_map R 1%N 1%N (@planar_nonflat_axis_point R t)=0).
  rewrite planar_nonflat_first_block_coordinate planar_nonflat_last_block_zero
    planar_nonflat_axis_first_coordinate planar_nonflat_axis_second_coordinate.
  by split; first by rewrite (ltW ht0) (ltW ht1).
have hE : support 1%N (A-B) `<=` ([set e1] `|` [set 0]).
  have hUnion := @current_support_linear_union R h2 2%N 1%N
    (Full 2%N) (hFull 2%N) (-1) B A.
  rewrite scaleN1r addrC in hUnion.
  move=> x hx; have [hB|hA] := @hUnion x hx.
  - right; exact: (@point_multivector_current_support R h2 2%N 1%N
      (Full 2%N) (hFull 2%N) 0 Logic.I _ x hB).
  - left; exact: (@point_multivector_current_support R h2 2%N 1%N
      (Full 2%N) (hFull 2%N) e1 Logic.I _ x hA).
have hRecover : K=T+(A-B).
  by rewrite (@planar_nonflat_current_product_difference R h2 T hT) subrK.
have hUnion := @current_support_linear_union R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) 1 T (A-B).
rewrite scale1r -hRecover in hUnion.
have [hHere|hEndpoint] := @hUnion (@planar_nonflat_axis_point R t) hK; first exact: hHere.
have [hAt1|hAt0] := @hE (@planar_nonflat_axis_point R t) hEndpoint.
- have hCoord := congr1 (fun x : R_n R 2%N => x ord0) hAt1.
  rewrite planar_nonflat_axis_first_coordinate /planar_nonflat_first_vector
    /coordinate_basis ffunE eqxx in hCoord.
  by rewrite hCoord ltxx in ht1.
- have hCoord := congr1 (fun x : R_n R 2%N => x ord0) hAt0.
  rewrite planar_nonflat_axis_first_coordinate ffunE in hCoord.
  by rewrite hCoord ltxx in ht0.
Qed.

(** Source for [planar_nonflat_current_support]: the
    literal support equality of the original
    example, with both endpoints retained by
    ambient closedness of actual current support.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_support :
  support 1%N T=@planar_nonflat_unit_segment R.
Proof.
have hClosedOwn := @current_whole_support_closed R h2 2%N 1%N (hFull 2%N) T.
have hClosedInner := (@inner_norm_closedP R (R_n R 2%N)
  (@euclidean_inner_product R 2%N) (@euclidean_inner_productP R 2%N)
  (support 1%N T)).2 hClosedOwn.
have hClosed : closed ((@planar_nonflat_axis_point R) @^-1` support 1%N T : set (real_line_metric R)).
  exact ((@continuous_closedP [the topologicalType of real_line_metric R]
    [the topologicalType of inner_metric_space (@euclidean_inner_productP R 2%N)]
    (@planar_nonflat_axis_point R)).1 (@planar_nonflat_axis_point_continuous R)
    (support 1%N T) hClosedInner).
have hInside : real_open_interval (0:R) 1 `<=`
    ((@planar_nonflat_axis_point R) @^-1` support 1%N T).
  move=> t [ht0 ht1]; exact: planar_nonflat_current_interior_support ht0 ht1.
have hAt0 : support 1%N T (@planar_nonflat_axis_point R 0).
  exact (@hClosed 0 (@closureS [the topologicalType of real_line_metric R]
    (real_open_interval (0:R) 1) _ hInside 0
    (@real_open_interval_left_endpoint_closure R 0 1 ltr01))).
have hAt1 : support 1%N T (@planar_nonflat_axis_point R 1).
  exact (@hClosed 1 (@closureS [the topologicalType of real_line_metric R]
    (real_open_interval (0:R) 1) _ hInside 1
    (@real_open_interval_right_endpoint_closure R 0 1 ltr01))).
apply: funext=> x; apply: propext; split; first exact: planar_nonflat_current_support_upper.
move=> [hx hAxis]; have [hx0 hx1] := andP hx.
rewrite -(@planar_nonflat_axis_recover R x hAxis).
case: (eqVneq (x ord0) 0)=> [->|h0]; first exact: hAt0.
case: (eqVneq (x ord0) 1)=> [->|h1]; first exact: hAt1.
apply: planar_nonflat_current_interior_support.
- by rewrite lt_neqAle eq_sym h0 hx0.
- by rewrite lt_neqAle h1 hx1.
Qed.

(** Source for [planar_nonflat_current_nonzero]: its
    exact nonempty support excludes the zero current.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_nonzero : T<>0.
Proof.
move=> hZero.
have hEmpty := (@current_empty_support_iff_zero R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) T).2 hZero.
have hAt : support 1%N T (@planar_nonflat_axis_point R 0).
  rewrite planar_nonflat_current_support.
  change ((0<=@planar_nonflat_axis_point R 0 ord0<=1) /\
    @planar_nonflat_axis_point R 0 ord_max=0).
  rewrite planar_nonflat_axis_first_coordinate planar_nonflat_axis_second_coordinate.
  by split; first by rewrite lexx ler01.
exact: (@hEmpty _ hAt).
Qed.
End PlanarNonflatCurrentSupport.
