(** Federer (1969), 4.1.32, pp. 392–393,
    third proposition: the affine deformation chain
    of every original simplex is integral polyhedral
    under the printed simplex-cylinder plane condition.
    Follow the degree induction and homotopy boundary
    formula. The same actual chain belongs to the
    real class as well.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP CurrentSimplexFrame
  CurrentSpaces CurrentBoundary FlatCurrentsUP CurrentLocallyFlatBoundary
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineHomotopyFormula
  CurrentAffineChainFullTargetLinear CurrentFlatLipschitzPushforwardSealed
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralSimplexUnion PolyhedralUnionFiniteSums OpenSimplexGeometry
  ProjectiveSegmentMaps ProjectiveSimplexHull ProjectiveSimplexImages ProjectiveDeformationGeometry
  ProjectiveDeformationDegreeGeometry ProjectiveDeformationDegreePolyhedral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectiveDeformationPolyhedral.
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
Hypothesis hGeometry:is_projective_deformation_plane_geometry A f g.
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

(** Source for [projective_deformation_integral_polyhedral]:
    the original h#([0,1] times [u_0,...,u_m])
    is integral polyhedral, Federer 4.1.32,
    pp. 392–393. Preserve both original projective
    maps and the plane condition only for genuine
    simplexes. Degenerate tuples are handled separately. *)
Theorem projective_deformation_integral_polyhedral m (v:'I_(m.+1)->X):
  (forall i,A (v i))->forall hFlat:Flat m (Open m v),
    Integral (1+m)%N (Chain m (Open m v) hFlat).
Proof.
move=>hVertices hFlat.
exact:(@projective_deformation_degree_integral_polyhedral R h2 n nu U hU
  f g hFLocal hGLocal A hAU hConvex hFProjective hGProjective
  (@projective_deformation_original_degree_geometry R n nu A f g hGeometry)
  m v hVertices hFlat).
Qed.

(** Source for [projective_deformation_real_polyhedral]:
    the third proposition with the real polyhedral
    class, required by the final paragraph of
    Federer 4.1.32, p. 393. The proved
    integral conclusion is stronger for this same
    single-simplex deformation. *)
Theorem projective_deformation_real_polyhedral m (v:'I_(m.+1)->X)
    (hVertices:forall i,A (v i)) (hFlat:Flat m (Open m v)):
  @is_polyhedral_current R h2 nu (1+m)%N Full hFull (Chain m (Open m v) hFlat).
Proof.
apply:integral_polyhedral_union_is_polyhedral.
exact:projective_deformation_integral_polyhedral hVertices hFlat.
Qed.

(** Source for [projective_deformation_simplex_chains]: Federer 4.1.32,
    p. 393, concludes integral polyhedrality for every tuple of vertices
    in A. The entire simplex lies in U by convexity, which supplies
    the flatness needed to form its deformation chain. The last paragraph
    on the same page gives the real polyhedral conclusion as well. *)
Theorem projective_deformation_simplex_chains m (v : 'I_(m.+1) -> X)
    (hVertices : forall i, A (v i)) :
  exists hFlat : Flat m (Open m v),
    Integral (1+m)%N (Chain m (Open m v) hFlat) /\
    @is_polyhedral_current R h2 nu (1+m)%N Full hFull (Chain m (Open m v) hFlat).
Proof.
have hHull := @simplex_convex_hull_in_domain R n m A U v hConvex hAU hVertices.
pose hFlat := @open_simplex_current_flat R h2 n U hU m v hHull.
exists hFlat; have hIntegral := @projective_deformation_integral_polyhedral m v hVertices hFlat.
split; first exact: hIntegral.
exact: (@integral_polyhedral_union_is_polyhedral R h2 nu (1+m)%N Full hFull
  (Chain m (Open m v) hFlat) hIntegral).
Qed.
End ProjectiveDeformationPolyhedral.
