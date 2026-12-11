(** Federer (1969), 4.1.32, p. 393: lower
    affine planes have zero variation for an
    original polyhedral m-current. Its actual
    plane restriction is polyhedral by the
    printed finite closed-side assertion, and flat
    support vanishing of 4.1.15 forces this
    restriction to zero.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom AffineSubspaceSpace RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentMeasurableRestrictionVariation
  CurrentNormalOriginalFlat CurrentFlatAffinePlaneSupport
  PolyhedralCurrentAlgebra PolyhedralNormal AffinePlaneCurrentRestriction
  PolyhedralAffinePlaneRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralAffinePlaneVariationNull.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m d:nat.
Hypothesis hDegree:(d<m)%N.
Local Notation Full:=(fun _:R_n R n=>True).
Local Notation hFull:=(fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R
  (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation FT:=(current_domain R n Full).
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.
Variable A:set (R_n R n).
Hypothesis hA:@is_affine_subspace_dim R (R_n R n) d A.
Variable T:@current_space R h2 n Full hFull m.
Hypothesis hT:@is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m Full hFull T hT).

(** Source for [real_polyhedral_lower_plane_variation_null]:
    zero original variation on every affine
    d-plane with d<m, supporting the overlaps
    of distinct containing planes in the
    final decomposition of 4.1.32, p. 393.
    Unlike a cutting-hyperplane hypothesis, this
    statement permits every lower-plane dimension and
    every original representation witness. *)
Theorem real_polyhedral_lower_plane_variation_null:
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  mu [set x:FT|A (set_val x)]=0%E.
Proof.
move=>hPoly.
pose S:=@affine_plane_current_restriction R h2 n m d Full hFull T hT A hA.
pose L:=@polyhedral_affine_plane_compact_index R n d K A hA.
have hPolyS:=@real_polyhedral_affine_plane_restriction R h2 n m d K A hA T hT hPoly.
have hNormal:=@real_polyhedral_current_normal_support R h2 n m Full hFull L S hPolyS.
have hSupport:@current_support R h2 n Full hFull m S `<=` A.
  move=>x hx;exact:(hNormal.2 x hx).2.
pose hFlat:=@current_normal_original_flat R h2 n m Full hFull S hNormal.1.
have hZero:=@current_flat_affine_plane_support_zero R h2 n d m hDegree
  Full hFull A hA S hFlat hSupport.
have hMass:=@current_measurable_restriction_mass R h2 n m Full hFull T hT
  [set x:FT|A (set_val x)]
  (@affine_plane_current_restriction_measurable R h2 n m d Full hFull T hT A hA).
change (@CurrentMass.value R h2 n m Full hFull S=mu [set x:FT|A (set_val x)]) in hMass.
rewrite hZero current_mass_zero in hMass;exact:esym hMass.
Qed.

(** Source for [integral_polyhedral_lower_plane_variation_null]:
    the same original lower-plane nullity for
    integral polyhedral currents, via their already
    specified real-span inclusion, supporting 4.1.32,
    p. 393. *)
Corollary integral_polyhedral_lower_plane_variation_null:
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  mu [set x:FT|A (set_val x)]=0%E.
Proof.
move=>hPoly;apply:real_polyhedral_lower_plane_variation_null.
exact:integral_polyhedral_current_is_polyhedral hPoly.
Qed.
End PolyhedralAffinePlaneVariationNull.
