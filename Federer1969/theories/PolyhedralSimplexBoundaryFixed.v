(** Federer (1969), 4.1.32, p. 393: the actual
    alternating simplex boundary is integral polyhedral in the
    original vertex hull. Retain a common exact compact index
    for all faces and only the original integer signs.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import OrientedSimplexCurrentUP
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerConvex ConvexHull SmoothCompactSet CurrentSpaces
  CurrentBoundary OrientedSimplexCurrentSealed OrientedSimplexCurrentBoundary
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralFullSimplex
  PolyhedralSimplexUnion PolyhedralFiniteFamilies.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_simplex_full_hull_index]: the compact
    hull K chosen for a single generator in the halfspace argument,
    Federer 4.1.32, p. 393. This packages the original literal hull;
    it selects neither a point nor an enlarged carrier. *)
Definition polyhedral_simplex_full_hull_index (R:realType) n m
    (v:'I_(m.+1)->R_n R n):
  smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n))
    (fun _=>True):=
  @Build_smooth_compact_set R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (fun _=>True) (@polyhedral_simplex_vertex_hull R n m v)
    (fun _ _=>Logic.I) (@polyhedral_simplex_full_hull_compact R n m v).

(** Source for [integral_polyhedral_fixed_signed]: the integral
    signs of every original boundary face remain in the same
    generated subgroup, supporting Federer 4.1.32, p. 393. This
    does not assume closure under arbitrary real multiplication. *)
Lemma integral_polyhedral_fixed_signed (R:realType) (h2:(1+1:R)!=0)
    n m (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (T:@current_space R h2 n U hU m):
  @integral_polyhedral_current_class R h2 n m U hU K T->forall k,
    @integral_polyhedral_current_class R h2 n m U hU K ((-1:R)^+k*:T).
Proof.
move=>hT;elim=>[|k ih].
- by rewrite expr0 scale1r.
- rewrite exprS mulN1r scaleNr;exact:integral_polyhedral_current_negate ih.
Qed.

(** Source for [integral_polyhedral_simplex_boundary_fixed]: the
    exact original boundary belongs to the integral class indexed
    by its original vertex hull, the inductive input to the
    halfspace cone proof in Federer 4.1.32, p. 393. *)
Theorem integral_polyhedral_simplex_boundary_fixed (R:realType)
    (h2:(1+1:R)!=0) n j (v:'I_(j.+2)->R_n R n):
  @integral_polyhedral_current_class R h2 n j (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x)
    (@polyhedral_simplex_full_hull_index R n j.+1 v)
    (@current_boundary R h2 n j (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x)
      (@OrientedSimplexCurrent.value R h2 n j.+1 v)).
Proof.
rewrite oriented_simplex_current_boundary.
apply:integral_polyhedral_fixed_finite_family=>k.
apply:integral_polyhedral_fixed_signed.
have hFaceHull:@polyhedral_simplex_vertex_hull R n j (current_simplex_face v k)
    `<=` @polyhedral_simplex_vertex_hull R n j.+1 v.
  apply:convex_hull_least;last exact:convex_hull_convex.
  move=>x [i <-];apply:convex_hull_includes.
  by exists (lift k i).
have hGenerator:=@integral_polyhedral_current_generator R h2 n j
  (fun _=>True)
  (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x)
  (@polyhedral_simplex_full_hull_index R n j.+1 v)
  (current_simplex_face v k) hFaceHull.
by rewrite polyhedral_full_simplex in hGenerator.
Qed.
