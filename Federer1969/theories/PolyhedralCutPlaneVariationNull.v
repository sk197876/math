(** Federer (1969), 4.1.32, p. 393: cutting
    hyperplanes carry no variation of a polyhedral current
    of higher degree. Apply the original two closed
    halfspace restrictions, then the previously proved flat
    support-dimension theorem. This proves nullity rather
    than assuming it for the finite cell arrangement.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AffineSubspaceSpace SmoothCompactSet CurrentDomain
  CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionIntersection
  HalfspaceCurrentRestriction PolyhedralHalfspaceGeometry PolyhedralHalfspaceRestriction
  PolyhedralCurrentAlgebra PolyhedralNormal NormalCurrentsUP CurrentNormalOriginalFlat
  CurrentFlatAffinePlaneSupport MeasureUP MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralCutPlaneVariationNull.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m d:nat.
Hypothesis hDegree:(d<m)%N.
Local Notation X:=(R_n R n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation FT:=(current_domain R n Full).
Variable a:Hom X R^o.
Variable c:R.
Hypothesis hPlane:@is_affine_subspace_dim R X d [set x|a x=c].
Variable K:smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.
Variable T:@current_space R h2 n Full hFull m.
Variable hT:@is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m Full hFull T hT).

(** Source for [real_polyhedral_cut_plane_variation_null]:
    the actual original variation of a real polyhedral
    m-current is zero on any cutting affine d-plane
    with d<m, supporting the lower-plane overlaps in
    the last proposition of 4.1.32, p. 393.
    The plane and all representation witnesses are original. *)
Theorem real_polyhedral_cut_plane_variation_null:
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  mu [set x:FT|a (set_val x)=c]=0%E.
Proof.
move=>hPoly.
pose A:set FT:=[set x|a (set_val x)<=c].
pose B:set FT:=[set x|(-a) (set_val x)<= -c].
pose hA:=@halfspace_current_restriction_measurable R h2 n m Full hFull a c T hT.
pose hB:=@halfspace_current_restriction_measurable R h2 n m Full hFull (-a) (-c) T hT.
pose S:=@halfspace_current_restriction R h2 n m Full hFull a c T hT.
pose hS:=@halfspace_current_restriction_representable R h2 n m Full hFull a c T hT.
pose K1:=@polyhedral_halfspace_compact_index R n Full K a c.
have hPolyS:=@real_polyhedral_halfspace_restriction R h2 n a c m K T hPoly hT.
pose Q:=@halfspace_current_restriction R h2 n m Full hFull (-a) (-c) S hS.
pose hBS:=@halfspace_current_restriction_measurable R h2 n m Full hFull
  (-a) (-c) S hS.
pose K2:=@polyhedral_halfspace_compact_index R n Full K1 (-a) (-c).
have hPolyQ:=@real_polyhedral_halfspace_restriction R h2 n (-a) (-c) m
  K1 S hPolyS hS.
have hNormalQ:=@real_polyhedral_current_normal_support R h2 n m
  Full hFull K2 Q hPolyQ.
have hSupport:@current_support R h2 n Full hFull m Q `<=` [set x|a x=c].
  move=>x hx;have hK2:=hNormalQ.2 x hx.
  have hUpper:a x<=c:=hK2.1.2.
  have hLower:(-a) x<= -c:=hK2.2.
  change (is_true (-a x<= -c)) in hLower.
  rewrite lerN2 in hLower.
  apply/eqP;by rewrite eq_le hUpper hLower.
have hFlatQ:=@current_normal_original_flat R h2 n m Full hFull Q hNormalQ.1.
have hZero:=@current_flat_affine_plane_support_zero R h2 n d m hDegree
  Full hFull [set x|a x=c] hPlane Q hFlatQ hSupport.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
pose hAB:=@measure_measurable_intersection R FT mu hm A B hA hB.
have hIntersection:=@current_measurable_restriction_intersection R h2 n m
  Full hFull T hT A hA hS B hB hBS hAB.
change (Q=@current_measurable_restriction R h2 n m Full hFull T hT
  (A `&` B) hAB) in hIntersection.
have hMass:=@current_measurable_restriction_mass R h2 n m Full hFull
  T hT (A `&` B) hAB.
rewrite -hIntersection hZero current_mass_zero in hMass.
have hSet:(A `&` B)=[set x:FT|a (set_val x)=c].
  apply/seteqP;split.
  - move=>x [hUpper hLower].
    change (is_true (-a (set_val x)<= -c)) in hLower.
    rewrite lerN2 in hLower.
    apply/eqP;by rewrite eq_le hUpper hLower.
  - move=>x hx;split.
    + change (is_true (a (set_val x)<=c));by rewrite hx lexx.
    + change (is_true (-a (set_val x)<= -c));by rewrite hx lexx.
rewrite -hSet;exact:esym hMass.
Qed.

(** Source for [integral_polyhedral_cut_plane_variation_null]:
    the same original cutting-plane nullity for integral
    polyhedral chains, supporting the positive-integer cell
    decomposition of 4.1.32, p. 393. Real-span inclusion
    is the preceding original definition of 4.1.22. *)
Corollary integral_polyhedral_cut_plane_variation_null:
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  mu [set x:FT|a (set_val x)=c]=0%E.
Proof.
move=>hPoly;apply:real_polyhedral_cut_plane_variation_null.
exact:integral_polyhedral_current_is_polyhedral hPoly.
Qed.
End PolyhedralCutPlaneVariationNull.
