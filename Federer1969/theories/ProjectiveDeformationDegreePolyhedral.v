(** Federer (1969), 4.1.32, pp. 392–393,
    a degree-aware extension of the third proposition.
    The original induction and homotopy boundary formula
    need the containing-plane condition only in possible
    target chain degrees. Both polyhedral conclusions and
    all degenerate input tuples are retained.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import ProjectiveSimplexHull OrientedSimplexCurrentUP
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP CurrentSimplexFrame
  CurrentSpaces CurrentBoundary FlatCurrentsUP CurrentLocallyFlatBoundary
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineHomotopyFormula
  CurrentAffineChainFullTargetLinear CurrentFlatLipschitzPushforwardSealed
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralSimplexUnion PolyhedralUnionFiniteSums OpenSimplexGeometry
  ProjectiveSegmentMaps ProjectiveSimplexImages ProjectiveDeformationGeometry ProjectiveDeformationDegreeGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectiveDeformationDegreePolyhedral.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Variables f g:X->Y.
Hypotheses (hFLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f)
  (hGLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) U g).
Variable A:set X.
Hypothesis hAU:A `<=` U.
Hypothesis hConvex:is_inner_convex A.
Hypotheses (hFProjective:is_projective_on A f) (hGProjective:is_projective_on A g).
Hypothesis hGeometry:is_degree_aware_projective_deformation_plane_geometry A f g.
Local Notation Open:=(fun m v=>@open_oriented_simplex_current R h2 n m U hU v).
Local Notation Flat:=(fun m=>@is_flat_current R h2 n m U hU).
Local Notation Chain:=(fun m (T:@current_space R h2 n U hU m) hT=>
  @CurrentLipschitzAffineChain.value R h2 n nu m U Full hU hFull f g
    hFLocal hGLocal T hT (fun t x ht hx=>I)).
Local Notation FImage:=(fun m=>@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U Full hU hFull f (fun x hx=>I) hFLocal).
Local Notation GImage:=(fun m=>@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U Full hU hFull g (fun x hx=>I) hGLocal).
Local Notation Integral:=(fun m=>@is_integral_polyhedral_current R h2 nu m Full hFull).

(** Source for [projective_deformation_degree_endpoints]: the
    preceding projective simplex identity makes both
    original endpoint images integral polyhedral, the
    input to the homotopy boundary induction in
    4.1.32, pp. 392–393. *)
Local Lemma projective_deformation_degree_endpoints m (v:'I_(m.+1)->X)
    (hVertices:forall i,A (v i)) (hFlat:Flat m (Open m v)):
  Integral m (GImage m (Open m v) hFlat-FImage m (Open m v) hFlat).
Proof.
cbv beta.
rewrite (@projective_simplex_image R h2 n nu U hU g hGLocal A hAU hConvex
  hGProjective m v hVertices hFlat).
rewrite (@projective_simplex_image R h2 n nu U hU f hFLocal A hAU hConvex
  hFProjective m v hVertices hFlat).
apply:integral_polyhedral_union_add.
- exact:integral_polyhedral_simplex_union.
- apply:integral_polyhedral_union_negate;exact:integral_polyhedral_simplex_union.
Qed.

(** Source for [projective_deformation_degree_integral_polyhedral]:
    the original h#([0,1] times [u_0,...,u_m])
    is integral polyhedral under the degree-aware
    auxiliary geometry. This strengthens the printed
    third proposition of 4.1.32, pp. 392–393,
    while retaining both original projective maps,
    every genuine simplex and every degenerate tuple. *)
Theorem projective_deformation_degree_integral_polyhedral m (v:'I_(m.+1)->X):
  (forall i,A (v i))->forall hFlat:Flat m (Open m v),
    Integral (1+m)%N (Chain m (Open m v) hFlat).
Proof.
elim:m v=>[|m ih] v hVertices hFlat.
- have hPoint : is_nondegenerate_current_simplex v.
    move=>c _ i; exfalso; by have := ltn_ord i; rewrite ltn0.
  apply:(@projective_deformation_degree_from_boundary R h2 n nu U hU f g
    hFLocal hGLocal A hGeometry 0%N v hVertices hPoint hFlat).
  have hEndpoints:=@projective_deformation_degree_endpoints 0%N v hVertices hFlat.
  have hFormula:=@current_lipschitz_affine_homotopy_zero_formula R h2 n nu
    U Full hU hFull f g (fun x hx=>I) (fun x hx=>I) hFLocal hGLocal
    (Open 0%N v) hFlat (fun t x ht hx=>I).
  by rewrite -hFormula.
- case:(pselect (is_nondegenerate_current_simplex v))=>hNondegenerate.
  + apply:(@projective_deformation_degree_from_boundary R h2 n nu U hU f g
      hFLocal hGLocal A hGeometry m.+1 v hVertices hNondegenerate hFlat).
    pose S:=Open m.+1 v.
    pose B:=@current_boundary R h2 n m U hU S.
    pose hB:=@flat_current_boundary R h2 n m U hU S hFlat.
    pose Faces:=fun k:'I_(m.+2)=>Open m (current_simplex_face v k).
    pose a:=fun k:'I_(m.+2)=>(-1:R)^+(k:nat).
    have hFaces:forall k,Flat m (Faces k).
      move=>k;apply:open_simplex_current_flat.
      exact:(@simplex_convex_hull_in_domain R n m A U
        (current_simplex_face v k) hConvex hAU (fun i=>hVertices (lift k i))).
    have hBoundary:B=\sum_k a k*:Faces k.
      exact:(@open_simplex_current_boundary R h2 n U hU m v).
    pose Sum:=\sum_k a k*:Faces k.
    pose hSum:Flat m Sum:=eq_ind B (Flat m) hB Sum hBoundary.
    have hInput:=@current_affine_chain_full_congruence R h2 n nu m U hU
      f g hFLocal hGLocal B Sum hB hSum hBoundary.
    have hLinear:=@current_affine_chain_full_weighted_sum R h2 n nu m U hU
      f g hFLocal hGLocal (m.+2) a Faces hFaces hSum.
    have hPolyB:Integral m.+1 (Chain m B hB).
      rewrite hInput hLinear;apply:integral_polyhedral_union_alternating_sum=>k.
      exact:ih (current_simplex_face v k) (fun i=>hVertices (lift k i)) (hFaces k).
    have hFormula:=@current_lipschitz_affine_homotopy_positive_formula R h2 n nu
      U Full hU hFull f g (fun x hx=>I) (fun x hx=>I) hFLocal hGLocal
      m S hFlat (fun t x ht hx=>I).
    have hBoundaryChain:@current_boundary R h2 nu m.+1 Full hFull
        (Chain m.+1 S hFlat)=GImage m.+1 S hFlat-FImage m.+1 S hFlat-Chain m B hB.
      by rewrite hFormula addrK.
    rewrite hBoundaryChain;apply:integral_polyhedral_union_add.
    * exact:projective_deformation_degree_endpoints hVertices hFlat.
    * exact:integral_polyhedral_union_negate hPolyB.
  + exact:(@projective_deformation_degenerate R h2 n nu U hU f g
      hFLocal hGLocal m.+1 v hFlat hNondegenerate).
Qed.

(** Source for [projective_deformation_degree_real_polyhedral]:
    the third proposition with the real polyhedral
    class, required by the final paragraph of
    Federer 4.1.32, p. 393. The proved
    integral conclusion is stronger for this same
    single-simplex deformation. *)
Theorem projective_deformation_degree_real_polyhedral m (v:'I_(m.+1)->X)
    (hVertices:forall i,A (v i)) (hFlat:Flat m (Open m v)):
  @is_polyhedral_current R h2 nu (1+m)%N Full hFull (Chain m (Open m v) hFlat).
Proof.
apply:integral_polyhedral_union_is_polyhedral.
exact:projective_deformation_degree_integral_polyhedral hVertices hFlat.
Qed.
End ProjectiveDeformationDegreePolyhedral.
