(** Federer (1969), 4.1.32, p. 393: restriction
    to an affine plane preserves both original
    polyhedral classes with the exact compact
    intersection index. Apply the printed finite
    closed-side theorem to the independently proved
    plane presentation.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom AffineSubspaceSpace RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet SmoothCompactSetExtensionality
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentMeasurableRestrictionWhole PolyhedralCurrentAlgebra PolyhedralFiniteHalfspaces
  FiniteHalfspaceCurrentRestriction PolyhedralFiniteCurrentRestriction
  AffinePlaneFiniteHalfspaces AffinePlaneCurrentRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralAffinePlaneRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m d:nat.
Local Notation Full:=(fun _:R_n R n=>True).
Local Notation hFull:=(fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R
  (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x).
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.
Variable A:set (R_n R n).
Hypothesis hA:@is_affine_subspace_dim R (R_n R n) d A.
Variable T:@current_space R h2 n Full hFull m.
Hypothesis hT:@is_integration_representable_current R h2 n m Full hFull T.
Local Notation Index:=(@polyhedral_affine_plane_compact_index R n d K A hA).
Local Notation Cut:=(@affine_plane_current_restriction R h2 n m d Full hFull T hT A hA).

(** Source for [polyhedral_plane_restriction_presentation]:
    every exact finite-side presentation gives the
    same original plane cut and compact index,
    supporting 4.1.32, p. 393. The
    proof does not compare chosen densities. *)
Local Lemma polyhedral_plane_restriction_presentation q
    (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R):
  A=@polyhedral_finite_halfspaces R n q a c->
  Index=@polyhedral_finite_halfspace_index R n q K a c /\
  Cut=@finite_halfspace_current_restriction R h2 n m q Full hFull a c T hT.
Proof.
move=>hSet;split.
- apply:smooth_compact_set_extensionality;by rewrite /Index
    /polyhedral_affine_plane_compact_index /= hSet.
- unfold affine_plane_current_restriction,finite_halfspace_current_restriction.
  apply:current_measurable_restriction_set_congruence.
  by rewrite hSet.
Qed.

(** Source for [integral_polyhedral_affine_plane_restriction]:
    the original integral chain restricted to
    a containing affine plane is still
    integral polyhedral in exactly K intersect A,
    supporting the final decomposition of 4.1.32,
    p. 393. The compact K need
    not be convex. *)
Theorem integral_polyhedral_affine_plane_restriction:
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  @integral_polyhedral_current_class R h2 n m Full hFull Index Cut.
Proof.
move=>hPoly;have[q [a [c hSet]]]:=@affine_plane_finite_halfspaces R n d A hA.
have[hIndex hCut]:=polyhedral_plane_restriction_presentation hSet.
rewrite hIndex hCut;exact:(@integral_polyhedral_finite_halfspace_restriction R h2
  n m q a c K T hPoly hT).
Qed.

(** Source for [real_polyhedral_affine_plane_restriction]:
    the same exact plane cut preserves
    the original real algebraic polyhedral span,
    required by the final paragraph of
    4.1.32, p. 393. *)
Theorem real_polyhedral_affine_plane_restriction:
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  @polyhedral_current_subspace R h2 n m Full hFull Index Cut.
Proof.
move=>hPoly;have[q [a [c hSet]]]:=@affine_plane_finite_halfspaces R n d A hA.
have[hIndex hCut]:=polyhedral_plane_restriction_presentation hSet.
rewrite hIndex hCut;exact:(@real_polyhedral_finite_halfspace_restriction R h2
  n m q a c K T hPoly hT).
Qed.
End PolyhedralAffinePlaneRestriction.
