(** Federer (1969), 4.1.32, p. 393: the complete
    original closed affine halfspace restriction proposition, for
    both integral and real polyhedral chains. Follow the printed
    degree induction on actual simplex generators, the original
    point-join cone split, and the independent least-subgroup and
    least-real-span laws. The index is exactly K intersect A.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion SmoothCompactSet
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralNormal PolyhedralFullSimplex
  OrientedSimplexCurrentSealed OrientedSimplexNormal
  PolyhedralHalfspaceGeometry HalfspaceCurrentRestriction
  HalfspaceCurrentRestrictionAlgebra PolyhedralHalfspaceExtension
  PolyhedralHalfspaceZeroDegree PolyhedralHalfspaceSimplexStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralHalfspaceRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation Index:=(smooth_compact_set hNX Full).
Variable a:Hom X R^o.
Variable c:R.

(** Source for [integral_polyhedral_halfspace_restriction]:
    T in P^integer_(m,K) implies T restricted {a<=c} belongs to
    P^integer_(m,K intersect {a<=c}), the fourth proposition of
    Federer 4.1.32, p. 393. K need not be convex. All representation
    witnesses give this exact actual restriction, including at the
    cutting hyperplane, in degree zero and for empty intersections. *)
Theorem integral_polyhedral_halfspace_restriction m (K:Index)
    (T:@current_space R h2 n Full hFull m):
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  forall hT:@is_integration_representable_current R h2 n m Full hFull T,
    @integral_polyhedral_current_class R h2 n m Full hFull
      (@polyhedral_halfspace_compact_index R n Full K a c)
      (@halfspace_current_restriction R h2 n m Full hFull a c T hT).
Proof.
elim:m K T=>[|j ih] K T hPoly hT.
- exact:(@integral_polyhedral_halfspace_zero_degree R h2 n K a c T hT hPoly).
- have hGenerators:forall vertices:'I_(j.+2)->X,
      @polyhedral_simplex_vertex_hull R n j.+1 vertices
        `<=` smooth_compact_carrier K->
      forall hOpen:@is_integration_representable_current R h2 n j.+1
        Full hFull (@open_oriented_simplex_current R h2 n j.+1
          Full hFull vertices),
      @integral_polyhedral_current_class R h2 n j.+1 Full hFull
        (@polyhedral_halfspace_compact_index R n Full K a c)
        (@halfspace_current_restriction R h2 n j.+1 Full hFull a c
          (@open_oriented_simplex_current R h2 n j.+1 Full hFull vertices) hOpen).
    move=>vertices hHull hOpen.
    pose S:=@OrientedSimplexCurrent.value R h2 n j.+1 vertices.
    pose hS:=(@oriented_simplex_current_normal R h2 n j.+1 vertices).1.1.
    have hEqual:=@polyhedral_full_simplex R h2 n j.+1 vertices.
    have hRestriction:=@halfspace_restriction_congruence R h2 n j.+1
      Full hFull a c
      (@open_oriented_simplex_current R h2 n j.+1 Full hFull vertices)
      S hOpen hS hEqual.
    rewrite hRestriction.
    exact:(@integral_polyhedral_halfspace_simplex_step R h2 n j a c
      ih K vertices hHull hS).
  have[_ hResult]:=@integral_polyhedral_halfspace_from_simplex_cuts R h2
    n j.+1 Full hFull K a c hGenerators T hPoly.
  exact:hResult hT.
Qed.

(** Source for [real_polyhedral_halfspace_restriction]: the same
    exact fixed-index halfspace statement with arbitrary real
    polyhedral chains, required by the final paragraph of Federer
    4.1.32, p. 393. The underlying class is the original algebraic
    real span, not a mass or flat closure. *)
Theorem real_polyhedral_halfspace_restriction m (K:Index)
    (T:@current_space R h2 n Full hFull m):
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  forall hT:@is_integration_representable_current R h2 n m Full hFull T,
    @polyhedral_current_subspace R h2 n m Full hFull
      (@polyhedral_halfspace_compact_index R n Full K a c)
      (@halfspace_current_restriction R h2 n m Full hFull a c T hT).
Proof.
move=>hPoly hT.
have hGenerators:forall vertices:'I_(m.+1)->X,
    @polyhedral_simplex_vertex_hull R n m vertices
      `<=` smooth_compact_carrier K->
    forall hOpen:@is_integration_representable_current R h2 n m
      Full hFull (@open_oriented_simplex_current R h2 n m Full hFull vertices),
    @integral_polyhedral_current_class R h2 n m Full hFull
      (@polyhedral_halfspace_compact_index R n Full K a c)
      (@halfspace_current_restriction R h2 n m Full hFull a c
        (@open_oriented_simplex_current R h2 n m Full hFull vertices) hOpen).
  move=>vertices hHull hOpen.
  apply:integral_polyhedral_halfspace_restriction.
  exact:(@integral_polyhedral_current_generator R h2 n m
    Full hFull K vertices hHull).
have[_ hResult]:=@real_polyhedral_halfspace_from_simplex_cuts R h2
  n m Full hFull K a c hGenerators T hPoly.
exact:hResult hT.
Qed.

(** Source for [integral_polyhedral_current_halfspace_cut]: Federer 4.1.32,
    p. 393, fourth proposition. Membership in the integral class supplies
    the integration representation of T by 4.1.22. The restricted
    current belongs to the class at the exact compact set K intersect A. *)
Corollary integral_polyhedral_current_halfspace_cut m (K:Index)
    (T:@current_space R h2 n Full hFull m)
    (hPoly:@integral_polyhedral_current_class R h2 n m Full hFull K T):
  exists hT:@is_integration_representable_current R h2 n m Full hFull T,
    @integral_polyhedral_current_class R h2 n m Full hFull
      (@polyhedral_halfspace_compact_index R n Full K a c)
      (@halfspace_current_restriction R h2 n m Full hFull a c T hT).
Proof.
pose hT:=(@integral_polyhedral_current_normal_support R h2 n m Full hFull K T hPoly).1.1.1.
exists hT;exact:(@integral_polyhedral_halfspace_restriction m K T hPoly hT).
Qed.

(** Source for [real_polyhedral_current_halfspace_cut]: Federer 4.1.32,
    p. 393, fourth proposition and final paragraph. A real polyhedral
    chain has an integration representation by 4.1.22. Its restriction
    to the closed side lies in the real class at K intersect A. *)
Corollary real_polyhedral_current_halfspace_cut m (K:Index)
    (T:@current_space R h2 n Full hFull m)
    (hPoly:@polyhedral_current_subspace R h2 n m Full hFull K T):
  exists hT:@is_integration_representable_current R h2 n m Full hFull T,
    @polyhedral_current_subspace R h2 n m Full hFull
      (@polyhedral_halfspace_compact_index R n Full K a c)
      (@halfspace_current_restriction R h2 n m Full hFull a c T hT).
Proof.
pose hT:=(@real_polyhedral_current_normal_support R h2 n m Full hFull K T hPoly).1.1.1.
exists hT;exact:(@real_polyhedral_halfspace_restriction m K T hPoly hT).
Qed.
End PolyhedralHalfspaceRestriction.
