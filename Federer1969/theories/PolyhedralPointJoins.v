(** Federer (1969), 4.1.32, p. 392: a
    point join of an integral polyhedral chain is
    integral polyhedral; the same holds for its real
    span. Follow the generated-group laws of 4.1.22,
    p. 379, and the original simplex prepend identity
    of 4.1.11, p. 365.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient TopologicalGroupUP
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  Biorthogonal InnerConvex ConvexHull SmoothCompactSet CurrentSpaces CurrentDirac
  CurrentCompactElementaryPushforwards CurrentCompactSmoothAlgebra
  CurrentCompactCurrentArithmetic CurrentJoinSealed CurrentJoinLaws
  CurrentJoinFiniteLinearity CurrentJoinCongruence OrientedSimplexCurrentSealed
  OrientedSimplexCurrentLaws OrientedSimplexPrepend PolyhedralCurrentGenerators
  PolyhedralCurrentAlgebra GeneratedAdditiveSubgroupUP GeneratedLinearSubspaceUP
  PolyhedralFullSimplex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralPointJoins.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C:=(fun d=>@current_space R h2 n Full hFull d).
Local Notation Compact:=(fun d (T:C d)=>@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull d T)).
Variables K L:smooth_compact_set hNX Full.
Variable u:X.
Hypothesis hu:smooth_compact_carrier L u.
Hypothesis hKL:smooth_compact_carrier K `<=` smooth_compact_carrier L.
Hypothesis hL:is_inner_convex (smooth_compact_carrier L).
Local Notation P:=(@dirac_current R h2 n Full hFull u).
Local Notation hP:=(@current_compact_dirac_support R h2 n Full hFull u I).
Local Notation Join:=(fun (T:C m) (hT:Compact m T)=>
  @CurrentJoin.value R h2 n 0%N m P T hP hT).
Local Notation IntegralSource:=(@integral_polyhedral_current_class R h2 n m Full hFull K).
Local Notation IntegralTarget:=(@integral_polyhedral_current_class R h2 n m.+1 Full hFull L).
Local Notation RealSource:=(@polyhedral_current_subspace R h2 n m Full hFull K).
Local Notation RealTarget:=(@polyhedral_current_subspace R h2 n m.+1 Full hFull L).

(** Source for [polyhedral_prepend_hull]: the new
    vertex u and every old vertex lie in the
    same convex compact index, as used for the
    point join in Federer 4.1.32, p. 392. *)
Lemma polyhedral_prepend_hull (v:'I_m.+1->X):
  @polyhedral_simplex_vertex_hull R n m v `<=` smooth_compact_carrier K->
  @polyhedral_simplex_vertex_hull R n m.+1 (ordinal_cons u v)
    `<=` smooth_compact_carrier L.
Proof.
move=>hHull;apply:convex_hull_least=>// y [i <-].
case:(unliftP ord0 i)=>[k ->|->].
- rewrite ordinal_consS;apply:hKL;apply:hHull.
  apply:convex_hull_includes;by exists k.
- by rewrite ordinal_cons0.
Qed.

(** Source for [point_join_generator]: the original
    point join prepends its point to the
    ordered simplex, 4.1.11, p. 365, used
    in the first proposition of 4.1.32, p. 392. *)
Local Lemma point_join_generator (T:C m):
  @polyhedral_simplex_generators R h2 n m Full hFull K T->
  Compact m T /\forall hT:Compact m T,IntegralTarget (Join T hT).
Proof.
move=>[v [hHull hValue]].
rewrite polyhedral_full_simplex in hValue;subst T.
split;first exact:oriented_simplex_current_compact.
move=>hT.
have hTarget:=@integral_polyhedral_current_generator R h2 n m.+1 Full hFull L
  (ordinal_cons u v) (polyhedral_prepend_hull hHull).
rewrite polyhedral_full_simplex in hTarget.
have hIndependent:=@current_join_proof_independent R h2 n 0%N m P
  (@OrientedSimplexCurrent.value R h2 n m v) hP hT hP
  (@oriented_simplex_current_compact R h2 n m v).
rewrite hIndependent -oriented_simplex_current_prepend.
exact:hTarget.
Qed.

(** Source for [integral_polyhedral_point_join_fixed]:
    the original point join preserves the integral
    class in any containing convex compact index,
    Federer 4.1.32, p. 392. Every compactness
    witness gives the same original current value. *)
Theorem integral_polyhedral_point_join_fixed (T:C m):
  IntegralSource T->Compact m T /\forall hT:Compact m T,IntegralTarget (Join T hT).
Proof.
pose Good (T:C m):Prop:=Compact m T /\
  forall hT:Compact m T,IntegralTarget (Join T hT).
have hGood:is_subgroup (fun S T:C m=>S+T) (fun T=>-T) 0 Good.
  constructor.
  - split;first exact:current_compact_zero_support.
    move=>hZero;rewrite current_join_second_zero;exact:integral_polyhedral_current_zero.
  - move=>S U0 [hS hSJoin] [hT hTJoin];split.
    + have h:=@current_compact_linear_support R h2 n m Full hFull 1 S U0 hS hT.
      by rewrite scale1r in h.
    + move=>hSum;rewrite (@current_join_second_add R h2 n 0%N m P hP S U0 hS hT hSum).
      exact:integral_polyhedral_current_add (hSJoin hS) (hTJoin hT).
  - move=>T0 [hT hTJoin];split.
    + have h:=@current_compact_scaled_support R h2 n m Full hFull T0 (-1) hT.
      by rewrite scaleN1r in h.
    + move=>hNeg.
      pose hScaled:=@current_compact_scaled_support R h2 n m Full hFull T0 (-1) hT.
      have hCongruence:=@current_join_current_congruence R h2 n 0%N m P P
        ((-1:R)*:T0) (-T0) hP hP hScaled hNeg (erefl P) (scaleN1r T0).
      have hScale:=@current_join_second_scale R h2 n 0%N m P hP (-1) T0 hT hScaled.
      have hValue:Join (-T0) hNeg= -Join T0 hT.
        apply:(eq_trans (esym hCongruence));by rewrite hScale scaleN1r.
      rewrite hValue;exact:integral_polyhedral_current_negate (hTJoin hT).
apply:(generated_additive_subgroup_least
  (@integral_polyhedral_current_class_laws R h2 n m Full hFull K) hGood).
exact:point_join_generator.
Qed.

(** Source for [real_polyhedral_point_join_fixed]: the
    corresponding real-span point join law, required by
    the last paragraph of Federer 4.1.32, p. 393.
    Coefficients are arbitrary real numbers. *)
Theorem real_polyhedral_point_join_fixed (T:C m):
  RealSource T->Compact m T /\forall hT:Compact m T,RealTarget (Join T hT).
Proof.
pose Good (T:C m):Prop:=Compact m T /\
  forall hT:Compact m T,RealTarget (Join T hT).
have hZero:Good (0:C m).
  split;first exact:current_compact_zero_support.
  move=>hZero;rewrite current_join_second_zero;exact:subspace_zero.
have hAdd:forall S T:C m,Good S->Good T->Good (S+T).
  move=>S U0 [hS hSJoin] [hT hTJoin];split.
  - have h:=@current_compact_linear_support R h2 n m Full hFull 1 S U0 hS hT.
    by rewrite scale1r in h.
  - move=>hSum;rewrite (@current_join_second_add R h2 n 0%N m P hP S U0 hS hT hSum).
    exact:subspace_add (hSJoin hS) (hTJoin hT).
have hScale:forall (c:R) (T:C m),Good T->Good (c*:T).
  move=>c T0 [hT hTJoin];split.
  - exact:(@current_compact_scaled_support R h2 n m Full hFull T0 c hT).
  - move=>hScaled;rewrite (@current_join_second_scale R h2 n 0%N m P hP c T0 hT hScaled).
    exact:(@subspace_scale R (C m.+1) RealTarget c (Join T0 hT) (hTJoin hT)).
pose GoodSpace:=@Subspace R (C m) Good hZero hAdd hScale.
apply:(generated_linear_subspace_least
  (@polyhedral_current_subspace_laws R h2 n m Full hFull K) (W:=GoodSpace)).
move=>S hS.
have [hCompact hJoin]:=integral_polyhedral_point_join_fixed hS.
split;first exact:hCompact.
move=>hProof;exact:integral_polyhedral_current_is_polyhedral (hJoin hProof).
Qed.
End PolyhedralPointJoins.
