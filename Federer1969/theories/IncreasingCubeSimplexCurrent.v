(** Federer (1969), 4.1.32, p. 393: identify
    one genuine original simplex with a literal restricted
    Euclidean current. Restrict the already proved unit-cube
    prism identity to its increasing chamber. Hyperplane
    vanishing removes every other summand, while the old
    coordinate-boundary nullity changes the open-box intersection
    to the closed chamber. The coefficient and vertex
    order remain exactly the original ones; no independent
    integration model of a simplex is substituted.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentIntegrationCriterion OrientedRectangleDomain ScalarSegmentFactors
  ScalarRectangleBox ScalarRectangleBoxMeasurable CurrentScalarRectangle
  OrientedSimplexCurrentSealed IncreasingCubeVertices IncreasingCubeChamber
  CompactCurrentSetRestriction CompactPolyhedralRestrictionAlgebra CurrentUnitCubeChamberCut
  PolyhedralScalarRectangles PolyhedralNormal EuclideanRestrictedCompactSupport
  EuclideanCharacteristicRestriction EuclideanRestrictionLaws EuclideanRestrictedCurrentSets
  UnitRectangleChamberGeometry EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IncreasingCubeSimplexCurrent.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation D:=(fun f=>oriented_rectangle_dimension (@scalar_segment_factors R f)).
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun d (x:R_n R d) (_:True)=>@norm_full_domain_interior R
  (R_n R d) (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation chamber:=(fun d=>@increasing_cube_chamber R d).
Local Notation hRegion:=(fun d=>@increasing_cube_chamber_polyhedral R d).
Local Notation hChamberMeas:=(fun d=>@compact_euclidean_region_measurable R d
  (chamber d) (hRegion d).1).
Local Notation EChamber:=(fun d=>@euclidean_fundamental_restricted_current R h2 d
  (chamber d) (hChamberMeas d)).

(** Source for [unit_rectangle_chamber_euclidean_current]: the
    literal original unit-rectangle current cut by the closed
    chamber is exactly E^m restricted to that chamber,
    supporting 4.1.32, p. 393. This uses the old
    exact rectangle identity and null coordinate boundaries,
    including the nonempty E^0 convention. *)
Theorem unit_rectangle_chamber_euclidean_current (f:seq (R*R)):
  all (fun a=>a==(0,1)) f->
  forall hT:@is_integration_representable_current R h2 (D f) (D f)
    (Full (D f)) (hFull (D f)) (@current_scalar_rectangle R h2 f),
  @current_compact_set_restriction R h2 (D f) (D f)
    (Full (D f)) (hFull (D f)) (chamber (D f)) (hRegion (D f)).1
    (@current_scalar_rectangle R h2 f) hT=EChamber (D f).
Proof.
move=>hUnit hT.
pose n:=D f.
pose B:=@scalar_rectangle_box R f.
pose hB:=@scalar_rectangle_box_measurable R f.
pose EB:=@euclidean_fundamental_restricted_current R h2 n B hB.
pose hEB:=@euclidean_restricted_current_representable R h2 n B hB.
have hRectangle:=@scalar_rectangle_full_euclidean_restriction R h2 f
  (@unit_scalar_rectangle_ordered R f hUnit).
have hCurrent:=@compact_polyhedral_restriction_congruence R h2 n n
  (Full n) (hFull n) (chamber n) (hRegion n)
  (@current_scalar_rectangle R h2 f) EB hT hEB hRectangle.
pose hBW:=@measure_measurable_intersection R (R_n R n)
  (@euclidean_lebesgue_measure R n) (euclidean_lebesgue_is_measure R n)
  B (chamber n) hB (hChamberMeas n).
have hIntersection:=@euclidean_compact_region_current_intersection R h2 n
  B (chamber n) hB (hRegion n).1 hBW hEB.
have hAlmost:=@euclidean_restricted_current_almost_sets R h2 n
  (B `&` chamber n) (chamber n) hBW (hChamberMeas n)
  (@unit_rectangle_chamber_almost_intersection R f hUnit).
exact:eq_trans hCurrent (eq_trans hIntersection hAlmost).
Qed.

(** Source for [unit_rectangle_simplex_euclidean_current]: the
    actual increasing path simplex in the original prism
    decomposition is the literal E^m chamber restriction,
    supporting the oriented-cell definition in 4.1.32,
    p. 393. Its normalization is obtained from the
    original coefficient one, not asserted from its support. *)
Theorem unit_rectangle_simplex_euclidean_current (f:seq (R*R)):
  all (fun a=>a==(0,1)) f->
  forall v:'I_((D f).+1)->R_n R (D f),is_increasing_cube_vertices v->
    @OrientedSimplexCurrent.value R h2 (D f) (D f) v=EChamber (D f).
Proof.
move=>hUnit v hV.
have hNormal:=@integral_polyhedral_union_normal R h2 (D f) (D f)
  (Full (D f)) (hFull (D f)) (@current_scalar_rectangle R h2 f)
  (@integral_polyhedral_scalar_rectangle_union R h2 f).
pose hT:=hNormal.1.1.
have hCube:=@current_unit_cube_chamber_cut R h2 f hT hUnit v hV.
have hEuclidean:=@unit_rectangle_chamber_euclidean_current f hUnit hT.
exact:eq_trans (esym hCube) hEuclidean.
Qed.

(** Source for [increasing_cube_simplex_euclidean_current]: in
    every dimension the original ordered simplex
    [0,e_1,e_1+e_2,...,sum e_i] is exactly E^m restricted
    to 1>=x_1>=...>=x_m>=0, supporting 4.1.32, p. 393.
    This follows from the old rectangular prism identity;
    m=0 remains the actual positive Dirac current. *)
Theorem increasing_cube_simplex_euclidean_current m
    (v:'I_(m.+1)->R_n R m):is_increasing_cube_vertices v->
  @OrientedSimplexCurrent.value R h2 m m v=EChamber m.
Proof.
move=>hV.
pose f:seq (R*R):=nseq m (0,1).
have hUnit:all (fun a=>a==(0,1)) f.
  by rewrite /f all_nseq eqxx orbT.
have hDimension:D f=m by rewrite scalar_rectangle_dimension /f size_nseq.
have hOriginal:=@unit_rectangle_simplex_euclidean_current f hUnit.
rewrite hDimension in hOriginal;exact:hOriginal v hV.
Qed.
End IncreasingCubeSimplexCurrent.
