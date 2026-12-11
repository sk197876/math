(** Federer (1969), 4.1.31, p.390:
    the printed current is the negative
    boundary of the horizontal segment times
    the point one-current. The endpoint signs
    follow the original Cartesian boundary law. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps
  ExteriorGrading ExteriorPowers ExteriorMaps ExteriorDegreeOneNorm
  ExteriorHomogeneousProducts CurrentZeroDegreeExteriorLaws CurrentSpaces CurrentDirac
  CurrentDiracDensity CurrentBoundary CurrentDirectionalDerivative CurrentDegreeTransportIdentity
  CurrentCartesianVectorProduct CurrentAmbientCartesianProduct CurrentAmbientProductBoundary
  CurrentAmbientRightPointProduct CurrentCartesianSecondDirectional CurrentCartesianPointVectors
  PointVectorBoundaryDerivative PointMultivectorCurrentSealed PointOneCurrent
  CurrentJoinDomain ScalarSegmentCoordinateValues OrientedSegmentCurrentSealed
  OrientedSegmentCurrentBoundary OrientedSimplexCurrentSealed OrientedSimplexCurrentLowDegrees
  PlaneSupremumNormLaws PlanarNonflatGeometry PlanarNonflatCoordinates
  PlanarNonflatCurrentUP PlanarNonflatCurrentAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PlanarNonflatProductFormula.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation Full := (fun d => fun _ : R_n R d => True).
Local Notation hFull := (fun d (x : R_n R d) (_ : True) =>
  @norm_full_domain_interior R (R_n R d) (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation e := (@coordinate_basis R 1%N ord0).
Local Notation e1 := (@planar_nonflat_first_vector R).
Local Notation e2 := (@planar_nonflat_second_vector R).
Local Notation S := (@current_join_time_segment R h2).
Local Notation Q := (@point_one_current R h2).
Local Notation Product := (fun i j => @current_ambient_cartesian_product R h2 1%N 1%N i j).
Local Notation H := (@OrientedSegmentCurrent.value R h2 2%N (Full 2%N) (hFull 2%N)
  0 e1 (fun _ _ => Logic.I)).
Local Notation A := (@PointMultivectorCurrent.value R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) e1 Logic.I (exterior_first_inclusion (R_n R 2%N) e2)).
Local Notation B := (@PointMultivectorCurrent.value R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) 0 Logic.I (exterior_first_inclusion (R_n R 2%N) e2)).
Local Notation D := (@current_directional_derivative R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) e2).

(** Source for [planar_nonflat_segment_point_product]:
    the actual scalar segment times the
    scalar Dirac is the actual horizontal
    segment, by the preceding simplex inclusion.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_segment_point_product :
  Product 1%N 0%N S (@dirac_current R h2 1%N (Full 1%N) (hFull 1%N) 0)=H.
Proof.
pose v (i : 'I_2) : R_n R 1%N :=
  if (nat_of_ord i) is 0%N then @euclidean_one_embed R 0 else @euclidean_one_embed R 1.
pose w (i : 'I_2) : R_n R 2%N :=
  if (nat_of_ord i) is 0%N then 0 else e1.
have hScalar := @oriented_simplex_current_segment R h2 1%N v (fun _ _=>Logic.I).
change (@OrientedSimplexCurrent.value R h2 1%N 1%N v=S) in hScalar.
have hPlane := @oriented_simplex_current_segment R h2 2%N w (fun _ _=>Logic.I).
change (@OrientedSimplexCurrent.value R h2 2%N 1%N w=H) in hPlane.
have hVertices : (fun i => @euclidean_block_join R 1%N 1%N (v i,0))=w.
  apply: funext=> i; have [->|->] := plane_coordinate_index_cases i.
  - change (@euclidean_block_join R 1%N 1%N (@euclidean_one_embed R 0,0)=0).
    by rewrite planar_nonflat_axis_block_point /planar_nonflat_axis_point scale0r.
  - change (@euclidean_block_join R 1%N 1%N (@euclidean_one_embed R 1,0)=e1).
    by rewrite planar_nonflat_axis_block_point /planar_nonflat_axis_point scale1r.
have hProduct := @current_ambient_right_point_simplex R h2 1%N 1%N
  (0 : R_n R 1%N) 1%N v.
by rewrite current_degree_transport_identity hScalar hVertices hPlane in hProduct.
Qed.

(** Source for [planar_nonflat_point_vector_product]:
    a scalar Dirac times the point
    one-current is the vertical point vector
    at the same horizontal parameter.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_point_vector_product (t : R) :
  Product 0%N 1%N
    (@dirac_current R h2 1%N (Full 1%N) (hFull 1%N) (@euclidean_one_embed R t)) Q=
  @PointMultivectorCurrent.value R h2 2%N 1%N (Full 2%N) (hFull 2%N)
    (@planar_nonflat_axis_point R t) Logic.I
    (exterior_first_inclusion (R_n R 2%N) e2).
Proof.
rewrite /point_one_current scalar_coordinate_top_first.
rewrite -(@point_multivector_scalar_unit_dirac R h2 1%N (Full 1%N) (hFull 1%N)
  (@euclidean_one_embed R t) Logic.I) current_ambient_point_vector_product.
have hCoefficient : @current_cartesian_vector_product R 1%N 1%N 0%N 1%N
    (@current_scalar_multivector_unit R 1%N)
    (exterior_first_inclusion (R_n R 1%N) e)=
    exterior_first_inclusion (R_n R 2%N) e2.
  rewrite /current_cartesian_vector_product /current_scalar_multivector_unit
    exterior_power_map_zeroth_scalar exterior_map_first_inclusion
    exterior_product_zeroth_scalar_left scale1r.
  exact: (congr1 (exterior_first_inclusion (R_n R 2%N))
    (@planar_nonflat_second_injection_unit R)).
by rewrite planar_nonflat_axis_block_point hCoefficient.
Qed.

(** Source for [planar_nonflat_transverse_product]: the
    derivative term of the printed action
    is the segment times the boundary
    of the point one-current, with its
    distributional minus sign retained.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_transverse_product :
  Product 1%N 0%N S (@current_boundary R h2 1%N 0%N (Full 1%N) (hFull 1%N) Q)=
    -D H.
Proof.
have hBoundary : @current_boundary R h2 1%N 0%N (Full 1%N) (hFull 1%N) Q=
    -@current_directional_derivative R h2 1%N 0%N (Full 1%N) (hFull 1%N) e
      (@dirac_current R h2 1%N (Full 1%N) (hFull 1%N) 0).
  rewrite /point_one_current scalar_coordinate_top_first.
  exact: point_vector_boundary_directional.
rewrite hBoundary -scaleN1r (bilZr (@current_ambient_cartesian_product_bilinear
  R h2 1%N 1%N 1%N 0%N)) scaleN1r.
by rewrite -current_ambient_cartesian_second_directional
  planar_nonflat_second_injection_unit planar_nonflat_segment_point_product.
Qed.

(** Source for [planar_nonflat_endpoint_product]: the
    scalar segment boundary gives exactly the
    printed positive endpoint at (1,0) minus
    the endpoint at (0,0).
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_endpoint_product :
  Product 0%N 1%N (@current_boundary R h2 1%N 0%N (Full 1%N) (hFull 1%N) S) Q=A-B.
Proof.
rewrite /current_join_time_segment oriented_segment_current_boundary
  (bilBl (@current_ambient_cartesian_product_bilinear R h2 1%N 1%N 0%N 1%N))
  !planar_nonflat_point_vector_product /planar_nonflat_axis_point scale1r scale0r.
reflexivity.
Qed.

(** Source for [planar_nonflat_current_product_boundary]:
    every independently specified printed current
    is minus boundary([0,1] times delta_0
    wedge e2). This is an identity
    of actual original current spaces.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_product_boundary
    (T : @current_space R h2 2%N (Full 2%N) (hFull 2%N) 1%N)
    (hT : @is_planar_nonflat_current R h2 T) :
  T= -@current_boundary R h2 2%N 1%N (Full 2%N) (hFull 2%N)
    (Product 1%N 1%N S Q).
Proof.
rewrite (@planar_nonflat_current_derivative_formula R h2 T hT)
  (@current_ambient_product_boundary_positive R h2 1%N 1%N 0%N S Q)
  planar_nonflat_endpoint_product
  planar_nonflat_transverse_product opprK opprD opprB.
by rewrite [RHS]addrC [RHS]addrA addrAC.
Qed.

(** Source for [planar_nonflat_current_product_difference]:
    the same product boundary, separated into
    its transverse term and the two
    endpoint corrections, for exact support comparison.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_product_difference
    (T : @current_space R h2 2%N (Full 2%N) (hFull 2%N) 1%N)
    (hT : @is_planar_nonflat_current R h2 T) :
  T=Product 1%N 0%N S
    (@current_boundary R h2 1%N 0%N (Full 1%N) (hFull 1%N) Q)-(A-B).
Proof.
by rewrite (@planar_nonflat_current_product_boundary T hT)
  (@current_ambient_product_boundary_positive R h2 1%N 1%N 0%N S Q)
  planar_nonflat_endpoint_product opprB.
Qed.
End PlanarNonflatProductFormula.
