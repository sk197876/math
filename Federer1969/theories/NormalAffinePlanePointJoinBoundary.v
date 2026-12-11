(** Federer (1969), 4.1.32, p. 393: the original
    simplex equals the point join of its boundary for every centre
    in its affine plane. Use 4.1.11's join boundary identity and
    4.1.15's vanishing above the support-plane dimension. The
    supporting theorem below needs normality only to obtain flatness
    of the join; every actual simplex already has this property.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AffineMaps AffineSubspaceSpace
  CurrentSpaces CurrentBoundary CurrentDirac CurrentDiracSmooth
  DiracCurrentBounds CurrentCompactElementaryPushforwards
  CurrentCompactBoundarySmooth CurrentDegreeTransportIdentity
  CurrentJoinSealed CurrentJoinLaws CurrentJoinBoundaryDegree
  CurrentJoinBoundaryFirstZero CurrentJoinNormal CurrentJoinConvexSupport
  NormalCurrentsUP CurrentNormalOriginalFlat CurrentFlatAffinePlaneSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalAffinePlanePointJoinBoundary.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>
  @norm_full_domain_interior R X NX x).
Variable A:set X.
Hypothesis hA:@is_affine_subspace_dim R X j.+1 A.
Variable T:@current_space R h2 n Full hFull j.+1.
Hypothesis hT:@is_normal_current R h2 n Full hFull j.+1 T.
Hypothesis hSupport:@current_support R h2 n Full hFull j.+1 T `<=` A.
Variable v:X.
Hypothesis hv:A v.
Local Notation P:=(@dirac_current R h2 n Full hFull v).
Local Notation hP:=(@current_compact_dirac_support R h2 n Full hFull v I).
Local Notation B:=(@current_boundary R h2 n j Full hFull T).
Local Notation hB:=(@current_compact_boundary_compact R h2 n j
  Full hFull T hT.2).

(** Source for [normal_affine_plane_point_join_boundary]: the literal
    T=delta_v join boundary T used before the closed-halfspace split
    in Federer 4.1.32, p. 393. The centre may lie anywhere in the
    containing plane; later it will be selected in the cut hull. *)
Theorem normal_affine_plane_point_join_boundary:
  T=@CurrentJoin.value R h2 n 0%N j P B hP hB.
Proof.
have hConvex:is_inner_convex A.
  have[a [W ->]]:=hA.
  move=>x y hx hy t ht0 ht1.
  apply:(@affine_coset_is_affine_subspace R X j.+1 a W
    x y (1-t) t hx hy).
  exact:subrK.
have hPoint:=@dirac_current_normal R h2 n Full hFull v I.
have hJoinNormal:=@current_join_normal R h2 n 0%N j.+1 P T hPoint hT.
have hJoinWitness:=@current_join_proof_independent R h2 n 0%N j.+1
  P T hPoint.2 hT.2 hP hT.2.
rewrite hJoinWitness in hJoinNormal.
have hJoinFlat:=@current_normal_original_flat R h2 n (0+1+j.+1)%N
  Full hFull (@CurrentJoin.value R h2 n 0%N j.+1 P T hP hT.2)
  hJoinNormal.
have hJoinSupport:@current_support R h2 n Full hFull (0+1+j.+1)%N
    (@CurrentJoin.value R h2 n 0%N j.+1 P T hP hT.2) `<=` A.
  apply:(@current_join_convex_support R h2 n 0%N j.+1 P T hP hT.2
    A hConvex)=>// x hx.
  have hPointValue:=@dirac_current_support_subset R h2 n Full hFull
    v I x hx.
  by rewrite hPointValue.
have hDegree:(j.+1<0+1+j.+1)%N:=ltnSn j.+1.
have hJoinZero:=@current_flat_affine_plane_support_zero R h2 n
  j.+1 (0+1+j.+1)%N hDegree Full hFull A hA
  (@CurrentJoin.value R h2 n 0%N j.+1 P T hP hT.2)
  hJoinFlat hJoinSupport.
have hFormula:=@current_join_boundary_first_zero R h2 n j P T hP hT.2.
rewrite /current_join_boundary /current_join_successor
  current_degree_transport_identity hJoinZero linear0
  (@dirac_current_total R h2 n Full hFull v I hP) scale1r in hFormula.
apply/eqP;rewrite -subr_eq0;apply/eqP;exact:esym hFormula.
Qed.
End NormalAffinePlanePointJoinBoundary.
