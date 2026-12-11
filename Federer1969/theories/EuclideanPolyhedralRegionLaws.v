(** Federer (1969), 4.1.32, p. 393: literal
    Euclidean region currents are oriented cells, finite
    intersections remain original regions, and a region
    current carried by a lower plane vanishes. Reuse
    the preceding cell definition, finite-cut theorem,
    normality and 4.1.15 support obstruction. No
    current model or triangulation is introduced.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals topology.
From Federer Require Import CurrentCartesianMapPullback TensorUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth
  AffineSubspaceSpace CurrentSpaces CurrentCompactMapProper
  CurrentCartesianMapClass CurrentJoinAffineSourcePushforward
  CurrentCompactPushforwardAlgebra CurrentElementaryPushforwards
  CurrentNormalOriginalFlat CurrentFlatAffinePlaneSupport
  EuclideanLebesgueDimensions EuclideanCharacteristicRestriction
  EuclideanRestrictionLaws EuclideanRestrictedCompactSupport
  PolyhedralConvexCellDefinitions PolyhedralFiniteArrangement
  PolyhedralFiniteInequalityCurrent PolyhedralNormal MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_polyhedral_region_cell]:
    the literal E^m restricted to an original
    compact finite-inequality region is itself an
    oriented convex cell by the identity affine
    image, exactly the definition of 4.1.32,
    p. 393. Arbitrary measurable witnesses,
    empty regions and dimension zero are retained. *)
Theorem euclidean_polyhedral_region_cell (R:realType) (h2:(1+1:R)!=0) m
    (W:set (R_n R m)) (hRegion:@is_compact_polyhedral_region R m W)
    (hW:measure_measurable (@euclidean_lebesgue_measure R m) W):
  @is_oriented_convex_cell R h2 m m
    (@euclidean_fundamental_restricted_current R h2 m W hW).
Proof.
pose X:=R_n R m.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose id:=fun x:X=>x.
pose hAffine:=@linear_affine_map R X X (linear_id X).
pose hGlobal:=@euclidean_affine_map_smooth R m m Full hFull id hAffine.
pose hSmooth:=@current_cartesian_factor_open_class R m m Full hFull id hGlobal.
pose hImage:=fun (x:X) (_:True)=>Logic.I.
pose hMeas:=@compact_euclidean_region_measurable R m W hRegion.1.
pose S:=@euclidean_fundamental_restricted_current R h2 m W hMeas.
pose hS:=@compact_euclidean_restricted_current_compact R h2 m W hMeas hRegion.1.
pose hProper:=@current_compact_map_proper R h2 m m m Full Full hFull S id hImage
  (norm_class_continuous (hSmooth 0%N)) hS.
have hIdentity:=@current_compact_identity_pushforward R h2 m Full hFull m
  S hS hImage hSmooth hProper.
have hCell:@polyhedral_oriented_cell_image R h2 m m W hRegion.1 id hAffine=S.
  exact:hIdentity.
exists W,hRegion,id,hAffine.
apply:(eq_trans _ (esym hCell)).
exact:(@euclidean_restricted_current_set_congruence R h2 m W W hW hMeas (erefl W)).
Qed.

(** Source for [compact_polyhedral_region_intersection]:
    the intersection of two original compact finite-
    inequality regions is another such region, supporting
    common-cell refinement in 4.1.32, p. 393.
    All closed boundary points and empty intersections
    remain in the literal set. *)
Theorem compact_polyhedral_region_intersection (R:realType) m
    (B C:set (R_n R m)):
  is_compact_polyhedral_region B->is_compact_polyhedral_region C->
    is_compact_polyhedral_region (B `&` C).
Proof.
move=>hB [_ [q [a [c hDescription]]]].
pose sign:{ffun 'I_q->bool}:=[ffun _=>true].
have hRegion:=@polyhedral_arrangement_region_polyhedral R m q B a c sign hB.
have hSet:@polyhedral_arrangement_region R m q B a c sign=B `&` C.
  apply/seteqP; split=>x [hx hSides].
  - split; first exact hx.
    apply:(hDescription x).2=>i.
    have h:=hSides i;by rewrite /sign ffunE in h.
  - split; first exact hx.
    move=>i;rewrite /sign ffunE;exact:(hDescription x).1 hSides i.
by rewrite hSet in hRegion.
Qed.

(** Source for [euclidean_polyhedral_region_lower_plane_zero]:
    a literal top-degree Euclidean region current
    carried by a lower-dimensional affine plane is
    zero, by 4.1.15, p. 373, supporting the
    common-cell multiplicity in 4.1.32, p. 393.
    Polyhedral membership, normality and flatness are
    derived from the preceding fifth proposition;
    they are not extra inputs. *)
Theorem euclidean_polyhedral_region_lower_plane_zero (R:realType)
    (h2:(1+1:R)!=0) n d (hDegree:(d<n)%N)
    (W P:set (R_n R n)) (hRegion:@is_compact_polyhedral_region R n W)
    (hW:measure_measurable (@euclidean_lebesgue_measure R n) W)
    (hP:@is_affine_subspace_dim R (R_n R n) d P):
  W `<=` P->@euclidean_fundamental_restricted_current R h2 n W hW=0.
Proof.
move=>hWP.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose T:=@euclidean_fundamental_restricted_current R h2 n W hW.
pose K:=@polyhedral_region_compact_index R n W hRegion.1.
have hPoly:=@integral_polyhedral_finite_inequality_current R h2 n W hRegion hW.
have hNormal:=(@integral_polyhedral_current_normal_support R h2 n n Full hFull K T hPoly).1.
have hFlat:=@current_normal_original_flat R h2 n n Full hFull T hNormal.
have hSupport:@current_support R h2 n Full hFull n T `<=` P.
  exact:subset_trans (@compact_euclidean_restricted_support R h2 n W hW hRegion.1) hWP.
exact:(@current_flat_affine_plane_support_zero R h2 n d n hDegree Full hFull
  P hP T hFlat hSupport).
Qed.
