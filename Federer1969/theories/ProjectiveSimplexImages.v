(** Federer (1969), 4.1.32, p. 392, second
    proposition: a locally Lipschitz map projective on
    convex A carries the actual ordered simplex to
    the ordered simplex of its vertex images.
    Follow the printed degree induction, exact boundary
    face images and closed flat difference supported
    in the target hull.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import CurrentNormalOriginalFlat DiracCurrentBounds OrientedSimplexCurrentUP
  Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP ConvexHull
  CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentDirac FlatCurrentsUP FlatCurrentUnion CurrentLocallyFlatBoundary
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzFiniteSum
  OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws OrientedSimplexCurrentBoundary
  OrientedSimplexNormal OrientedSimplexHullSupport CurrentFlatDiracImage
  PolyhedralCurrentGenerators OpenSimplexGeometry ProjectiveSegmentMaps
  ProjectiveSimplexHull CurrentFlatSimplexHullCycleZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectiveSimplexImages.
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
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Variable A:set X.
Hypothesis hAU:A `<=` U.
Hypothesis hConvex:is_inner_convex A.
Hypothesis hProjective:is_projective_on A f.
Local Notation Open:=(fun m v=>@open_oriented_simplex_current R h2 n m U hU v).
Local Notation F:=(fun m v=>@OrientedSimplexCurrent.value R h2 nu m v).
Local Notation Flat:=(fun m=>@is_flat_current R h2 n m U hU).
Local Notation Push:=(fun m=>@CurrentFlatLipschitzPushforward.value R h2 n nu m
  U Full hU hFull f (fun x hx=>I) hLocal).

(** Source for [projective_simplex_image]: the literal
    original simplex-image equality in 4.1.32, p. 392.
    Every vertex lies in convex A within the given
    open U. The flatness evidence is arbitrary;
    admissibility already proves that membership. *)
Theorem projective_simplex_image m (v:'I_(m.+1)->X):
  (forall i,A (v i))->forall hFlat:Flat m (Open m v),
    Push m (Open m v) hFlat=F m (fun i=>f (v i)).
Proof.
elim:m v=>[|m ih] v hVertices hFlat.
- pose D:=@dirac_current R h2 n U hU (v ord0).
  have hx:U (v ord0):=@hAU (v ord0) (hVertices ord0).
  have hDiracFlat:=@current_normal_original_flat R h2 n 0%N U hU D
    (@dirac_current_normal R h2 n U hU (v ord0) hx).
  have hPoint:=@open_oriented_simplex_point R h2 n U hU v.
  have hInput:=@current_flat_lipschitz_pushforward_congruence R h2 n nu 0%N
    U Full hU hFull f (fun x hx=>I) hLocal (Open 0%N v) D hFlat hDiracFlat hPoint.
  rewrite hInput oriented_simplex_current_point.
  exact:(@current_flat_dirac_image R h2 n nu U hU f hLocal (v ord0) hx hDiracFlat).
- pose S:=Open m.+1 v.
  pose Image:=Push m.+1 S hFlat.
  pose Target:=F m.+1 (fun i=>f (v i)).
  pose Faces:=fun k:'I_(m.+2)=>Open m (current_simplex_face v k).
  pose a:=fun k:'I_(m.+2)=>(-1:R)^+(k:nat).
  have hFaces:forall k,Flat m (Faces k).
    move=>k;apply:open_simplex_current_flat.
    exact:(@simplex_convex_hull_in_domain R n m A U
      (current_simplex_face v k) hConvex hAU (fun i=>hVertices (lift k i))).
  pose B:=@current_boundary R h2 n m U hU S.
  pose hB:=@flat_current_boundary R h2 n m U hU S hFlat.
  have hBoundary:B=\sum_k a k*:Faces k:=@open_simplex_current_boundary R h2 n U hU m v.
  pose Sum:=\sum_k a k*:Faces k.
  pose hSum:Flat m Sum:=eq_ind B (Flat m) hB Sum hBoundary.
  have hBoundaryInput:=@current_flat_lipschitz_pushforward_congruence R h2 n nu m
    U Full hU hFull f (fun x hx=>I) hLocal B Sum hB hSum hBoundary.
  have hSumImage:=@current_flat_lipschitz_weighted_sum R h2 n nu m
    U Full hU hFull f (fun x hx=>I) hLocal (m.+2) a Faces hFaces hSum.
  have hBoundaryImage:=@current_flat_lipschitz_pushforward_boundary R h2 n nu m
    U Full hU hFull f (fun x hx=>I) hLocal S hFlat hB.
  have hBoundaryEqual:@current_boundary R h2 nu m Full hFull Image=
      @current_boundary R h2 nu m Full hFull Target.
    rewrite hBoundaryImage hBoundaryInput hSumImage oriented_simplex_current_boundary.
    apply:eq_bigr=>k _;congr (_*: _).
    exact:ih (current_simplex_face v k) (fun i=>hVertices (lift k i)) (hFaces k).
  pose Q:=Image-Target.
  have hImageFlat:=proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n nu m.+1
    U Full hU hFull f (fun x hx=>I) hLocal S hFlat).
  have hTargetFlat:=@oriented_simplex_current_flat R h2 nu m.+1 (fun i=>f (v i)).
  have hQFlat:@is_flat_current R h2 nu m.+1 Full hFull Q.
    exact:(@subspace_sub R (@current_space R h2 nu Full hFull m.+1)
      (@flat_current_union_subspace R h2 nu m.+1 Full hFull)
      Image Target hImageFlat hTargetFlat).
  have hClosed:@current_boundary R h2 nu m Full hFull Q=0.
    rewrite /Q linearB.
    change (@current_boundary R h2 nu m Full hFull Image -
      @current_boundary R h2 nu m Full hFull Target = 0).
    by rewrite hBoundaryEqual subrr.
  pose H:=@polyhedral_simplex_vertex_hull R nu m.+1 (fun i=>f (v i)).
  have hImageSupport:@current_support R h2 nu Full hFull m.+1 Image `<=` H.
    move=>y hy.
    have[x hx <-]:=@current_flat_lipschitz_pushforward_support R h2 n nu m.+1
      U Full hU hFull f (fun x hx=>I) hLocal S hFlat y hy.
    apply:(@projective_simplex_hull_image R n nu m.+1 A f v hConvex hVertices hProjective).
    exists x;first exact:(@open_simplex_current_hull_support R h2 n U hU m.+1 v x hx).
    by [].
  have hTargetSupport:@current_support R h2 nu Full hFull m.+1 Target `<=` H.
    exact:oriented_simplex_current_hull_support.
  have hQSupport:@current_support R h2 nu Full hFull m.+1 Q `<=` H.
    have hUnion:=@current_support_linear_union R h2 nu m.+1 Full hFull (-1) Target Image.
    rewrite scaleN1r addrC in hUnion.
    move=>y hy;case:(@hUnion y hy)=>hSupport.
    + exact:@hTargetSupport y hSupport.
    + exact:@hImageSupport y hSupport.
  have hZero:=@current_flat_simplex_hull_cycle_zero R h2 nu m
    (fun i=>f (v i)) Q hQFlat hQSupport hClosed.
  exact: (subr0_eq hZero).
Qed.

(** Source for [projective_simplex_admissible]: the
    original convex source and its vertices provide
    the required flatness automatically, as used
    without a separate premise in 4.1.32,
    p. 392. This is an existence proof,
    not a new simplex definition. *)
Theorem projective_simplex_admissible m (v:'I_(m.+1)->X):
  (forall i,A (v i))->exists hFlat:Flat m (Open m v),
    Push m (Open m v) hFlat=F m (fun i=>f (v i)).
Proof.
move=>hVertices.
have hHull:@polyhedral_simplex_vertex_hull R n m v `<=` U.
  exact:(@simplex_convex_hull_in_domain R n m A U v hConvex hAU hVertices).
have hFlat:=@open_simplex_current_flat R h2 n U hU m v hHull.
exists hFlat;exact:projective_simplex_image hVertices hFlat.
Qed.
End ProjectiveSimplexImages.
