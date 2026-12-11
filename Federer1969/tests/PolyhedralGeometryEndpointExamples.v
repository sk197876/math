(** Actual-current endpoint cases for Federer (1969),
    4.1.32, pp. 392–393. The final positive-cell
    theorems are applied to the original unit segment,
    its negative and a noninteger real multiple. Empty
    compact indices are retained. These statements use
    only public specifications and existence laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import EuclideanOneNormDifferential
  Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  InnerConvex LipschitzUP LipschitzBasic LipschitzConstant
  SmoothCompactSet CurrentSpaces CurrentDirac DiracCurrentBounds
  CurrentAboveDimension CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentSegmentMapUP ScalarSegmentCoordinateValues
  OrientedSegmentCurrentSealed OrientedSegmentMass OrientedSimplexCurrentSealed
  OrientedSimplexCurrentLaws OrientedSimplexCurrentLowDegrees
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralSimplexUnion CurrentFiniteMassHomogeneity PolyhedralCellDecompositionUP
  PolyhedralConvexCellDefinitions OrientedSimplexConvexCell
  PolyhedralConvexCellDecomposition ProjectiveSegmentMaps OpenSimplexGeometry
  PolyhedralCurrentGenerators FlatCurrentsUP CurrentLipschitzAffineChainSealed
  ProjectiveDeformationDegreeGeometry ProjectiveDeformationDegreePolyhedral
  ProjectiveDeformationGeometry ProjectiveDeformationPolyhedral ProjectiveSimplexImages
  CurrentSimplexFrame CurrentBoundary CurrentLipschitzAffineHomotopyFormula
  FiniteCoordinates FiniteDimension FiniteBasisComparison GrassmannSubspaces
  AffineSubspaceSpace EuclideanCoordinatePlane.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PolyhedralGeometryEndpointExamples.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation X:=(R_n R 1%N).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R 1%N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R 1%N)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C:=( @current_space R h2 1%N Full hFull 1%N).
Local Notation M:=( @CurrentMass.value R h2 1%N 1%N Full hFull).
Local Notation v:=(fun i:'I_2=>@euclidean_one_embed R (i:nat)%:R).
Local Notation S:=( @OrientedSimplexCurrent.value R h2 1%N 1%N v).

(** Source for [polyhedral_endpoint_unit_segment_mass]:
    the original nonzero one-simplex of 4.1.11,
    p. 365, has mass one by 4.1.8,
    p. 362. It supplies an actual input for
    the positive-cell assertion of 4.1.32, p. 393. *)
Local Lemma polyhedral_endpoint_unit_segment_mass:M S= 1%:E.
Proof.
have hSegment:=@scalar_segment_full_domain R 0 1.
rewrite (@oriented_simplex_current_segment R h2 1%N v hSegment)
  (@oriented_segment_current_mass R h2 1%N Full hFull
    (@euclidean_one_embed R 0) (@euclidean_one_embed R 1) hSegment).
have hZero:@euclidean_one_embed R 0=(0:X).
  apply/ffunP=>i;by rewrite /euclidean_one_embed ffunE.
by rewrite hZero subr0 euclidean_one_norm_coordinate
  /euclidean_one_embed ffunE normr1.
Qed.

(** Source for [polyhedral_negative_interval_positive_cells]:
    the actual negative unit segment is an integral
    polyhedral chain, while 4.1.32, p. 393,
    represents it by positive integer cell coefficients.
    The final exact mass sum is one and the
    family is nonempty. This exercises orientation reversal
    without changing the original affine-image cell class. *)
Example polyhedral_negative_interval_positive_cells:
  exists q (r:'I_q->nat) (E:'I_q->C),
    (0<q)%N /\
    @is_integral_convex_cell_decomposition R h2 1%N 0%N (-S) q r E /\
    M (-S)= 1%:E.
Proof.
have hFinite:(M S < +oo)%E by rewrite polyhedral_endpoint_unit_segment_mass;exact:ltry.
have hMass:M (-S)= 1%:E.
  by rewrite (@current_finite_mass_negate R h2 1%N 1%N Full hFull S hFinite)
    polyhedral_endpoint_unit_segment_mass.
have hNonzero:(-S:C)<>0.
  move=>hZero;rewrite hZero current_mass_zero in hMass.
  have hBad:(0:R)= 1:=EFin_inj hMass.
  by have:=@oner_neq0 R;rewrite -hBad eqxx.
have hMember:=@integral_polyhedral_union_negate R h2 1%N 1%N Full hFull S
  (@integral_polyhedral_simplex_union R h2 1%N 1%N v).
have[q [r [E hLaw]]]:=@integral_polyhedral_union_convex_cell_decomposition
  R h2 1%N 0%N (-S) hMember.
have hPositive:(0<q)%N.
  case:q r E hLaw=>[|q] r E hLaw;last by [].
  have hZero:=integral_cell_current_sum hLaw.
  rewrite big_ord0 in hZero;exact:False_rect _ (hNonzero hZero).
exists q,r,E;exact:(conj hPositive (conj hLaw hMass)).
Qed.

(** Source for [polyhedral_half_interval_real_cells]:
    the real version of the last proposition in
    4.1.32, p. 393, applies to an actual
    one-half multiple of the unit interval. It
    retains arbitrary positive real coefficients, exact mass
    one-half and all original cell intersection clauses. *)
Example polyhedral_half_interval_real_cells:
  exists q (r:'I_q->R) (E:'I_q->C),
    (0<q)%N /\
    @is_real_convex_cell_decomposition R h2 1%N 0%N ((1/2:R)*:S) q r E /\
    M ((1/2:R)*:S)=(1/2:R)%:E.
Proof.
have hHalf:(0:R)<1/2 by lra.
have hFinite:(M S < +oo)%E by rewrite polyhedral_endpoint_unit_segment_mass;exact:ltry.
have hMass:M ((1/2:R)*:S)=(1/2:R)%:E.
  by rewrite (@current_finite_mass_homogeneous R h2 1%N 1%N Full hFull S (1/2) hFinite)
    polyhedral_endpoint_unit_segment_mass (ger0_norm (ltW hHalf)) mule1.
have hNonzero:((1/2:R)*:S:C)<>0.
  move=>hZero;rewrite hZero current_mass_zero in hMass.
  have hBad:(0:R)= 1/2:=EFin_inj hMass.
  by rewrite -hBad ltxx in hHalf.
have hMember:=@polyhedral_union_linear_combination R h2 1%N 1%N Full hFull
  (1/2:R) S 0 (@real_polyhedral_simplex_union R h2 1%N 1%N v)
  (@polyhedral_union_zero R h2 1%N 1%N Full hFull).
rewrite addr0 in hMember.
have[q [r [E hLaw]]]:=@real_polyhedral_union_convex_cell_decomposition
  R h2 1%N 0%N ((1/2:R)*:S) hMember.
have hPositive:(0<q)%N.
  case:q r E hLaw=>[|q] r E hLaw;last by [].
  have hZero:=real_cell_current_sum hLaw.
  rewrite big_ord0 in hZero;exact:False_rect _ (hNonzero hZero).
exists q,r,E;exact:(conj hPositive (conj hLaw hMass)).
Qed.

(** Source for [polyhedral_empty_index_cell_decompositions]:
    the zero current in the empty compact index
    satisfies both final cell theorems of 4.1.32,
    p. 393. No point, cell or nonempty
    carrier is supplied as an additional input. *)
Example polyhedral_empty_index_cell_decompositions:
  (exists q (r:'I_q->nat) (E:'I_q->C),
    @is_integral_convex_cell_decomposition R h2 1%N 0%N 0 q r E) /\
  (exists q (r:'I_q->R) (E:'I_q->C),
    @is_real_convex_cell_decomposition R h2 1%N 0%N 0 q r E).
Proof.
pose K:=@smooth_compact_empty R X NX hNX Full.
split.
- exact:(@integral_polyhedral_convex_cell_decomposition R h2 1%N 0%N K 0
    (@integral_polyhedral_current_zero R h2 1%N 1%N Full hFull K)).
- exact:(@real_polyhedral_convex_cell_decomposition R h2 1%N 0%N K 0
    (@subspace_zero R C (@polyhedral_current_subspace R h2 1%N 1%N Full hFull K))).
Qed.

Local Notation X0:=(R_n R 0%N).
Local Notation F0:=(fun _:X0=>True).
Local Notation hF0:=(fun (x:X0) (_:True)=>@norm_full_domain_interior R X0
  (inner_norm (@euclidean_inner_productP R 0%N)) x).
Local Notation D0:=( @dirac_current R h2 0%N F0 hF0 (0:X0)).

(** Source for [polyhedral_zero_point_literal_cell]:
    the actual positive zero-dimensional point is a
    literal affine-image convex cell under the definition
    in 4.1.32, p. 393. Its nonzero value
    also checks that the empty product source has
    not been replaced by the zero current. *)
Example polyhedral_zero_point_literal_cell:
  D0<>0 /\ @is_oriented_convex_cell R h2 0%N 0%N D0.
Proof.
split.
- move=>hZero.
  have[phi hOne]:=@dirac_current_unit_test R h2 0%N F0 hF0 (0:X0) Logic.I.
  rewrite hZero (linear0 (@current_value R h2 0%N F0 hF0 0%N))
    hom_zeroE in hOne.
  have hBad:(1:R)=0:=esym hOne.
  by have:=@oner_neq0 R;rewrite hBad eqxx.
- have hCell:=@oriented_simplex_convex_cell R h2 0%N 0%N
    (fun _:'I_1=>(0:X0)).
  by rewrite oriented_simplex_current_point in hCell.
Qed.

(** Source for [polyhedral_zero_target_degree_geometry]:
    the degree-aware auxiliary geometry for 4.1.32,
    pp. 392–393, imposes no impossible positive-dimensional
    plane in the zero-dimensional target. The literal
    printed all-dimensions predicate is not changed. *)
Example polyhedral_zero_target_degree_geometry:
  @is_degree_aware_projective_deformation_plane_geometry R 0%N 0%N F0
    (fun _:X0=>(0:X0)) (fun _:X0=>(0:X0)).
Proof. move=>m hWithin;by rewrite ltn0 in hWithin. Qed.

(** Source for [polyhedral_endpoint_zero_constant_local]:
    the actual constant endpoint maps are locally
    Lipschitz, by 2.2.7, p. 64, for the
    original deformation argument of 4.1.32, p. 393. *)
Local Lemma polyhedral_endpoint_zero_constant_local:
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    F0 (fun _:X0=>(0:X0)).
Proof.
apply:metric_lipschitz_is_local.
exact:(metric_lipschitz_of_bound (least_metric_lipschitz_bound
  (@metric_lipschitz_constant_map R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    F0 (0:X0)))).
Qed.
Local Notation hZeroLocal:=polyhedral_endpoint_zero_constant_local.
Local Notation v0:=(fun _:'I_1=>(0:X0)).
Local Notation Open0:=( @open_oriented_simplex_current R h2 0%N 0%N F0 hF0 v0).
Local Notation Chain0:=(fun hFlat:@is_flat_current R h2 0%N 0%N F0 hF0 Open0=>
  @CurrentLipschitzAffineChain.value R h2 0%N 0%N 0%N F0 F0 hF0 hF0
    (fun _:X0=>(0:X0)) (fun _:X0=>(0:X0)) hZeroLocal hZeroLocal Open0 hFlat
    (fun t x ht hx=>Logic.I)).

(** Source for [polyhedral_zero_target_actual_point_deformation]:
    apply the stronger final deformation theorem associated
    with 4.1.32, pp. 392–393, to the actual
    nonzero R^0 point current. Its stationary deformation
    is the actual zero one-current in R^0 and
    is integral polyhedral without a nonexistent affine
    line premise. The source current remains the point. *)
Example polyhedral_zero_target_actual_point_deformation:
  exists hFlat:@is_flat_current R h2 0%N 0%N F0 hF0 Open0,
    Open0=D0 /\
    @is_integral_polyhedral_current R h2 0%N 1%N F0 hF0 (Chain0 hFlat) /\
    Chain0 hFlat=0.
Proof.
have hFlat:=@open_simplex_current_flat R h2 0%N F0 hF0 0%N v0
  (fun x hx=>Logic.I).
have hConvex:@is_inner_convex R X0 F0 by move=>x y hx hy t ht0 ht1;exact:Logic.I.
have hProjective:@is_projective_on R X0 X0 F0 (fun _:X0=>(0:X0)).
  move=>u v hu hv t ht0 ht1;exists 0;split;first exact:lexx.
  split;first exact:ler01.
  by rewrite !scaler0 addr0.
have hPoly:=@projective_deformation_degree_integral_polyhedral R h2 0%N 0%N
  F0 hF0 (fun _:X0=>(0:X0)) (fun _:X0=>(0:X0)) hZeroLocal hZeroLocal
  F0 (fun x hx=>hx) hConvex hProjective hProjective
  polyhedral_zero_target_degree_geometry 0%N v0 (fun i=>Logic.I) hFlat.
have hZero:=@current_above_dimension R h2 0%N 1%N (ltn0Sn 0%N)
  F0 hF0 (Chain0 hFlat).
exists hFlat;split;first exact:open_oriented_simplex_point.
by split.
Qed.

(** Source for [polyhedral_point_line_constant_local]: the constant endpoint
    maps in the point-to-line case of Federer 4.1.32, pp. 392–393,
    have Lipschitz bound zero by 2.2.7, p. 64. *)
Local Lemma polyhedral_point_line_constant_local (c:X):
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    (real_norm_metric_space hNX) F0 (fun _:X0=>c).
Proof.
apply:metric_lipschitz_is_local.
exact:(metric_lipschitz_of_bound (least_metric_lipschitz_bound
  (@metric_lipschitz_constant_map R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    (real_norm_metric_space hNX) F0 c))).
Qed.
Local Notation End0:=(fun _:X0=>(0:X)).
Local Notation End1:=(fun _:X0=>@euclidean_one_embed R 1).
Local Notation hEnd0:=(polyhedral_point_line_constant_local (0:X)).
Local Notation hEnd1:=(polyhedral_point_line_constant_local (@euclidean_one_embed R 1)).
Local Notation PointLine:=(fun hFlat:@is_flat_current R h2 0%N 0%N F0 hF0 Open0=>
  @CurrentLipschitzAffineChain.value R h2 0%N 1%N 0%N F0 Full hF0 hFull
    End0 End1 hEnd0 hEnd1 Open0 hFlat (fun t x ht hx=>Logic.I)).

(** Source for [polyhedral_point_to_line_projective_deformation]: Federer
    4.1.32, pp. 392–393. Move the point of R^0 from zero to one in R^1.
    Its hull satisfies the printed condition in every dimension, and the
    integral polyhedral one-chain has boundary equal to the difference
    of the two prescribed point currents. *)
Example polyhedral_point_to_line_projective_deformation:
  exists hFlat:@is_flat_current R h2 0%N 0%N F0 hF0 Open0,
    @is_integral_polyhedral_current R h2 1%N 1%N Full hFull (PointLine hFlat) /\
    @is_polyhedral_current R h2 1%N 1%N Full hFull (PointLine hFlat) /\
    @current_boundary R h2 1%N 0%N Full hFull (PointLine hFlat)=
      @dirac_current R h2 1%N Full hFull (@euclidean_one_embed R 1)-
      @dirac_current R h2 1%N Full hFull (0:X).
Proof.
have hConvex:@is_inner_convex R X0 F0 by move=>x y hx hy t ht0 ht1;exact:Logic.I.
have hProjective (c:X):@is_projective_on R X0 X F0 (fun _:X0=>c).
  move=>u v hu hv s hs0 hs1;exists 0;split;first exact:lexx.
  split;first exact:ler01.
  by rewrite subr0 scale1r scale0r addr0.
have hPlanes:@is_projective_deformation_plane_geometry R 0%N 1%N F0 End0 End1.
  apply:(@projective_deformation_plane_geometry_iff_simplex_hulls R 0%N 1%N
    F0 End0 End1 hConvex).2.
  case=>[|j] E hEF [w [hIndependent hHull]].
  - have[W hW]:=@euclidean_last_coordinate_plane R 0%N 1%N.
    exists (affine_coset (0:X) W);split;first by exists (0:X),W.
    move=>t x ht hx;apply:(hW _).2;exact:(@coordinate_zero R _).
  - have hDimension:=@finite_independent_dimension R
      (finite_basis_vect (@coordinate_basisP R 0%N)) j.+1
      (current_simplex_edge_family w) hIndependent.
    by rewrite finite_basis_dimension card_ord in hDimension.
have[hFlat [hIntegral hReal]]:=@projective_deformation_simplex_chains R h2 0%N 1%N
  F0 hF0 End0 End1 hEnd0 hEnd1 F0 (fun x hx=>hx) hConvex
  (hProjective _) (hProjective _) hPlanes 0%N v0 (fun i=>Logic.I).
exists hFlat;split;first exact:hIntegral.
split;first exact:hReal.
have hBoundary:=@current_lipschitz_affine_homotopy_zero_formula R h2 0%N 1%N
  F0 Full hF0 hFull End0 End1 (fun x hx=>Logic.I) (fun x hx=>Logic.I)
  hEnd0 hEnd1 Open0 hFlat (fun t x ht hx=>Logic.I).
rewrite (@projective_simplex_image R h2 0%N 1%N F0 hF0 End1 hEnd1 F0
    (fun x hx=>hx) hConvex (hProjective _) 0%N v0 (fun i=>Logic.I) hFlat)
  (@projective_simplex_image R h2 0%N 1%N F0 hF0 End0 hEnd0 F0
    (fun x hx=>hx) hConvex (hProjective _) 0%N v0 (fun i=>Logic.I) hFlat)
  !oriented_simplex_current_point in hBoundary.
exact:esym hBoundary.
Qed.
End PolyhedralGeometryEndpointExamples.
