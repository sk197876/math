(** Federer (1969), 4.1.32, p. 393: the
    complete degree-zero halfspace assertion for both
    original polyhedral classes. Extend the actual
    point cut by the independent subgroup and
    real-span laws. The target index remains
    exactly K intersect A.  *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentIntegrationCriterion SmoothCompactSet PolyhedralCurrentGenerators
  PolyhedralCurrentAlgebra PolyhedralHalfspaceGeometry HalfspaceCurrentRestriction
  PolyhedralHalfspaceZeroSimplex PolyhedralHalfspaceExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralHalfspaceZeroDegree.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Variable K:smooth_compact_set hNX Full.
Variable a:Hom X R^o.
Variable c:R.
Local Notation L:=(@polyhedral_halfspace_compact_index R n Full K a c).
Variable T:@current_space R h2 n Full hFull 0%N.
Hypothesis hT:@is_integration_representable_current R h2 n 0%N Full hFull T.
Local Notation Restricted:=(@halfspace_current_restriction R h2 n 0%N Full hFull a c T hT).

(** Source for [integral_polyhedral_halfspace_zero_degree]:
    the original fourth proposition in degree zero,
    Federer 4.1.32, p. 393. All signs
    and repeated point contributions are allowed by
    the original integral subgroup. *)
Theorem integral_polyhedral_halfspace_zero_degree:
  @integral_polyhedral_current_class R h2 n 0%N Full hFull K T->
    @integral_polyhedral_current_class R h2 n 0%N Full hFull L Restricted.
Proof.
move=>hPoly.
have hGenerators:forall v:'I_1->X,
    @polyhedral_simplex_vertex_hull R n 0%N v `<=` smooth_compact_carrier K->
    forall hRep:@is_integration_representable_current R h2 n 0%N Full hFull
      (@open_oriented_simplex_current R h2 n 0%N Full hFull v),
    @integral_polyhedral_current_class R h2 n 0%N Full hFull L
      (@halfspace_current_restriction R h2 n 0%N Full hFull a c
        (@open_oriented_simplex_current R h2 n 0%N Full hFull v) hRep).
  exact:integral_polyhedral_halfspace_zero_simplex.
have[_ hResult]:=@integral_polyhedral_halfspace_from_simplex_cuts R h2 n 0%N
  Full hFull K a c hGenerators T hPoly.
exact:hResult hT.
Qed.

(** Source for [real_polyhedral_halfspace_zero_degree]:
    the same exact original cut for arbitrary
    real polyhedral zero-chains, required by the
    final paragraph of 4.1.32, p. 393. *)
Theorem real_polyhedral_halfspace_zero_degree:
  @polyhedral_current_subspace R h2 n 0%N Full hFull K T->
    @polyhedral_current_subspace R h2 n 0%N Full hFull L Restricted.
Proof.
move=>hPoly.
have hGenerators:forall v:'I_1->X,
    @polyhedral_simplex_vertex_hull R n 0%N v `<=` smooth_compact_carrier K->
    forall hRep:@is_integration_representable_current R h2 n 0%N Full hFull
      (@open_oriented_simplex_current R h2 n 0%N Full hFull v),
    @integral_polyhedral_current_class R h2 n 0%N Full hFull L
      (@halfspace_current_restriction R h2 n 0%N Full hFull a c
        (@open_oriented_simplex_current R h2 n 0%N Full hFull v) hRep).
  exact:integral_polyhedral_halfspace_zero_simplex.
have[_ hResult]:=@real_polyhedral_halfspace_from_simplex_cuts R h2 n 0%N
  Full hFull K a c hGenerators T hPoly.
exact:hResult hT.
Qed.
End PolyhedralHalfspaceZeroDegree.
