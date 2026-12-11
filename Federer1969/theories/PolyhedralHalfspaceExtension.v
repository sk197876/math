(** Federer (1969), 4.1.32, p. 393: once
    the simplex cuts are proved, the preceding
    least-subgroup and least-real-span laws extend the
    exact halfspace restriction to every original
    polyhedral chain in K. The target index is
    exactly K intersect A throughout. This supporting
    reduction does not assert the still separate
    positive-degree simplex cut.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import OpenSimplexGeometry
  Hom ModuleQuotient TopologicalGroupUP
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion
  NormalCurrentsUP NormalCurrentLinear CurrentRepresentableLinear SmoothCompactSet
  GeneratedAdditiveSubgroupUP GeneratedLinearSubspaceUP PolyhedralCurrentGenerators
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralNormal
  HalfspaceCurrentRestriction HalfspaceCurrentRestrictionAlgebra
  PolyhedralHalfspaceGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralHalfspaceExtension.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable a:Hom X R^o.
Variable c:R.
Local Notation L:=(@polyhedral_halfspace_compact_index R n U K a c).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation Normal:=(@is_normal_current R h2 n U hU m).
Local Notation Represented:=(@is_integration_representable_current R h2 n m U hU).
Local Notation Restrict:=(fun (T:C) (hT:Represented T)=>
  @halfspace_current_restriction R h2 n m U hU a c T hT).
Local Notation IntegralSource:=(@integral_polyhedral_current_class R h2 n m U hU K).
Local Notation IntegralTarget:=(@integral_polyhedral_current_class R h2 n m U hU L).
Local Notation RealSource:=(@polyhedral_current_subspace R h2 n m U hU K).
Local Notation RealTarget:=(@polyhedral_current_subspace R h2 n m U hU L).
Hypothesis hSimplexCut:forall (v:'I_(m.+1)->X),
  @polyhedral_simplex_vertex_hull R n m v `<=` smooth_compact_carrier K->
  forall hT:Represented (@open_oriented_simplex_current R h2 n m U hU v),
    IntegralTarget (Restrict (@open_oriented_simplex_current R h2 n m U hU v) hT).

(** Source for [integral_polyhedral_halfspace_from_simplex_cuts]:
    the exact generated-group extension in the fourth
    proposition of 4.1.32, p. 393. The
    independent simplex cut is the only geometric input;
    no index enlargement or signed restriction convention
    is introduced. *)
Theorem integral_polyhedral_halfspace_from_simplex_cuts (T:C):
  IntegralSource T->Normal T /\forall hT:Represented T,IntegralTarget (Restrict T hT).
Proof.
pose Good (T:C):Prop:=Normal T /\forall hT:Represented T,IntegralTarget (Restrict T hT).
have hZero:Good 0.
  split;first exact:normal_current_zero.
  move=>hT;rewrite (@halfspace_restriction_zero R h2 n m U hU a c hT).
  exact:integral_polyhedral_current_zero.
have hAdd:forall S T:C,Good S->Good T->Good (S+T).
  move=>S T0 [hS hSR] [hT hTR];split.
  - have h:=@normal_current_linear R h2 n U hU m 1 S T0 hS hT.
    by rewrite scale1r in h.
  - move=>hSum.
    have hCombination:Represented (1*:S+T0) by rewrite scale1r.
    have hCurrent:1*:S+T0=S+T0 by rewrite scale1r.
    have hCompare:=@halfspace_restriction_congruence R h2 n m U hU a c
      (1*:S+T0) (S+T0) hCombination hSum hCurrent.
    rewrite -hCompare (@halfspace_restriction_linear R h2 n m U hU a c
      1 S T0 hS.1.1 hT.1.1 hCombination) scale1r.
    exact:integral_polyhedral_current_add (hSR hS.1.1) (hTR hT.1.1).
have hNeg:forall T:C,Good T->Good (-T).
  move=>T0 [hT hTR];split.
  - have h:=@normal_current_linear R h2 n U hU m (-1) T0 0 hT
      (@normal_current_zero R h2 n U hU m).
    by rewrite addr0 scaleN1r in h.
  - move=>hNeg.
    pose hZeroRep:=@represented_current_zero R h2 n m U hU.
    pose hCombination:=@represented_current_linear R h2 n m U hU (-1) T0 0
      hT.1.1 hZeroRep.
    have hCurrent:(-1:R)*:T0+0= -T0 by rewrite scaleN1r addr0.
    have hCompare:=@halfspace_restriction_congruence R h2 n m U hU a c
      ((-1:R)*:T0+0) (-T0) hCombination hNeg hCurrent.
    rewrite -hCompare (@halfspace_restriction_linear R h2 n m U hU a c
      (-1) T0 0 hT.1.1 hZeroRep hCombination)
      (@halfspace_restriction_zero R h2 n m U hU a c hZeroRep) addr0 scaleN1r.
    exact:integral_polyhedral_current_negate (hTR hT.1.1).
have hGood:is_subgroup (fun S T:C=>S+T) (fun T=>-T) 0 Good.
  constructor;[exact:hZero|exact:hAdd|exact:hNeg].
apply:(generated_additive_subgroup_least
  (@integral_polyhedral_current_class_laws R h2 n m U hU K) hGood).
move=>S [v [hHull <-]];split.
- apply:open_simplex_current_normal.
  exact:subset_trans hHull (smooth_compact_in_domain K).
- exact:hSimplexCut v hHull.
Qed.

(** Source for [real_polyhedral_halfspace_from_simplex_cuts]:
    the same original simplex cuts extend to
    arbitrary real polyhedral chains, required by
    the final paragraph of 4.1.32, p. 393.
    The actual measurable restriction is real-linear. *)
Theorem real_polyhedral_halfspace_from_simplex_cuts (T:C):
  RealSource T->Normal T /\forall hT:Represented T,RealTarget (Restrict T hT).
Proof.
pose Good (T:C):Prop:=Normal T /\forall hT:Represented T,RealTarget (Restrict T hT).
have hZero:Good 0.
  split;first exact:normal_current_zero.
  move=>hT;rewrite (@halfspace_restriction_zero R h2 n m U hU a c hT).
  exact:subspace_zero.
have hLinear:forall (b:R) (S T:C),Good S->Good T->Good (b*:S+T).
  move=>b S T0 [hS hSR] [hT hTR];split.
  - exact:normal_current_linear hS hT.
  - move=>hSum;rewrite (@halfspace_restriction_linear R h2 n m U hU a c
      b S T0 hS.1.1 hT.1.1 hSum).
    exact:subspace_add (subspace_scale b (hSR hS.1.1)) (hTR hT.1.1).
have hAdd:forall S T:C,Good S->Good T->Good (S+T).
  move=>S T0 hS hT;have h:=hLinear 1 S T0 hS hT;by rewrite scale1r in h.
have hScale:forall (b:R) (T:C),Good T->Good (b*:T).
  move=>b T0 hT;have h:=hLinear b T0 0 hT hZero;by rewrite addr0 in h.
pose GoodSpace:=@Subspace R C Good hZero hAdd hScale.
apply:(generated_linear_subspace_least
  (@polyhedral_current_subspace_laws R h2 n m U hU K) (W:=GoodSpace)).
move=>S hS.
have[hNormal hRestriction]:=integral_polyhedral_halfspace_from_simplex_cuts hS.
split;first exact:hNormal.
move=>hRep;exact:integral_polyhedral_current_is_polyhedral (hRestriction hRep).
Qed.
End PolyhedralHalfspaceExtension.
