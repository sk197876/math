(** Federer (1969), 4.1.32, p. 393: cut the
    original cube simplex sum by the increasing chamber.
    The distinguished simplex is fixed. A simplex with
    an inverted coordinate order has its actual cut
    carried by a hyperplane and vanishes by 4.1.15.
    Original halfspace closure proves the cut flatness;
    it is not supplied as an extra hypothesis.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ConvexHull SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentMeasurableRestrictionSupport
  OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws OrientedSimplexNormal
  OrientedSimplexHullSupport PolyhedralCurrentGenerators PolyhedralCurrentAlgebra
  PolyhedralFullSimplex PolyhedralSimplexUnion PolyhedralNormal
  PolyhedralConvexCellDefinitions CompactCurrentSetRestriction
  PolyhedralCompactRegionRestriction CoordinateEqualityAffinePlane
  IncreasingCubeVertices IncreasingCubeChamber CurrentNormalOriginalFlat
  CurrentFlatAffinePlaneSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IncreasingCubeSimplexRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation chamber:=(@increasing_cube_chamber R n).
Local Notation hRegion:=(@increasing_cube_chamber_polyhedral R n).
Local Notation S:=(fun v=>@OrientedSimplexCurrent.value R h2 n n v).

(** Source for [increasing_cube_simplex_chamber_fixed]: the
    entire actual support of the distinguished simplex lies
    in its original closed increasing chamber, so its
    chamber restriction is itself, supporting 4.1.32, p. 393. *)
Theorem increasing_cube_simplex_chamber_fixed
    (v:'I_(n.+1)->X) (hT:@is_integration_representable_current R h2 n n
      Full hFull (S v)):
  is_increasing_cube_vertices v->
  @current_compact_set_restriction R h2 n n Full hFull
    chamber hRegion.1 (S v) hT=S v.
Proof.
move=>hIncreasing.
apply:(@current_measurable_restriction_support_full R h2 n n Full hFull
  (S v) hT [set x:current_domain R n Full|chamber (set_val x)]
  (@compact_current_set_variation_measurable R h2 n n Full hFull
    chamber hRegion.1 (S v) hT))=>x hx.
rewrite -(@increasing_cube_chamber_hull R n v hIncreasing).
exact:(@oriented_simplex_current_hull_support R h2 n n v (set_val x) hx).
Qed.
End IncreasingCubeSimplexRestriction.

Section InvertedCubeSimplexRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation chamber:=(@increasing_cube_chamber R n).
Local Notation hRegion:=(@increasing_cube_chamber_polyhedral R n).
Local Notation S:=(fun v=>@OrientedSimplexCurrent.value R h2 n n v).

(** Source for [inverted_simplex_chamber_restriction_zero]: an
    original top-dimensional simplex whose vertices all satisfy
    x_i<=x_k with i<k has zero restriction to the
    increasing chamber. The exact cut support lies in
    {x_i=x_k}, an (m-1)-plane, so 4.1.15 applies.
    This removes the other summands of the original
    cube formula in 4.1.32, p. 393. *)
Theorem inverted_simplex_chamber_restriction_zero
    (v:'I_(n.+1)->X) (i k:'I_n) (hik:(i<k)%N)
    (hOrder:forall r,v r i<=v r k)
    (hT:@is_integration_representable_current R h2 n n Full hFull (S v)):
  @current_compact_set_restriction R h2 n n Full hFull
    chamber hRegion.1 (S v) hT=0.
Proof.
pose Hull:=@polyhedral_simplex_vertex_hull R n n v.
pose K:=@Build_smooth_compact_set R X NX hNX Full Hull (fun _ _=>Logic.I)
  (@polyhedral_simplex_full_hull_compact R n n v).
have hPoly:@integral_polyhedral_current_class R h2 n n Full hFull K (S v).
  have hGenerator:=@integral_polyhedral_current_generator R h2 n n Full hFull
    K v (fun x hx=>hx).
  by rewrite polyhedral_full_simplex in hGenerator.
pose Q:=@current_compact_set_restriction R h2 n n Full hFull
  chamber hRegion.1 (S v) hT.
pose L:=@polyhedral_compact_region_index R n K chamber hRegion.1.
have hQPoly:=@integral_polyhedral_compact_region_restriction R h2 n n
  chamber hRegion K (S v) hPoly hT.
have hQ:=@integral_polyhedral_current_normal_support R h2 n n Full hFull L Q hQPoly.
have hOpposite:Hull `<=` [set x:X|x i<=x k].
  apply:convex_hull_least.
  - move=>x [r <-];exact:hOrder r.
  - move=>x y hx hy t ht0 ht1.
    change (is_true (((1-t)*:x+t*:y) i<=((1-t)*:x+t*:y) k)).
    rewrite !ffunE.
    have h1t : 0<=1-t by rewrite subr_ge0.
    exact: lerD (ler_wpM2l h1t hx) (ler_wpM2l ht0 hy).
have hSupport:@current_support R h2 n Full hFull n Q `<=` [set x:X|x i=x k].
  move=>x hx;have hIndex:=hQ.2 x hx.
  have hUpper:x i<=x k:=hOpposite x hIndex.1.
  have hLower:x k<=x i:=hIndex.2.2 i k (ltnW hik).
  apply/eqP;by rewrite eq_le hUpper hLower.
have hDifferent:i!=k by rewrite -val_eqE /= neq_ltn hik.
have hPlane:=@coordinate_equality_affine_plane R j i k hDifferent.
exact:(@current_flat_affine_plane_support_zero R h2 n j n (ltnSn j)
  Full hFull [set x:X|x i=x k] hPlane Q
  (@current_normal_original_flat R h2 n n Full hFull Q hQ.1) hSupport).
Qed.
End InvertedCubeSimplexRestriction.
