(** Federer (1969), 4.2.29, p. 434. The original complex
    hull dimension controls the support of a real current
    after the paired-coordinate identification. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates FiniteDualDimension StandardHermitian
  ScalarRestriction NormClosureLaws
  HermitianUP RealNormUP NormMetric InnerNorm HilbertFormCompactness
  ComplexScalarSealed ComplexNormUP HolomorphicCoordinateNorm
  SetGermUP SetGermSealed SetGermLaws SetGermExistence SetGermOrder
  SetGermBooleanOrder
  SetGermBoundary CommutativeIdealUP HolomorphicGermRing
  HolomorphicGermNoetherian HolomorphicGermVanishingSealed
  HolomorphicGermVanishingIdeal HolomorphicIdealDepthMonotonicity
  HolomorphicSetLocalDepth HolomorphicDepthSealed
  HolomorphicVarietyGermUP HolomorphicVarietyGermBooleanClosure
  HolomorphicIdealVarietyGermUP HolomorphicIdealVarietyGermSealed
  HolomorphicIdealVarietyGermOrder HolomorphicIdealVarietyVanishingLaws
  HolomorphicIrreducibleComponentsUP HolomorphicIrreducibleGermUP
  HolomorphicIrreducibleComponentsSealed Federer3412ComponentDimension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainSupportDepth.
Variable R : realType.
Variable n : nat.
Local Notation C := (ComplexScalars.C R).
Local Notation X := (coordinate_space C n).
Local Notation NX := (@holomorphic_coordinate_norm R n).
Local Notation hNX := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation G := (@set_germ_space XT 0).
Local Notation A := [the comNzRingType of (@holomorphic_germ_ring R X NX hNX
  0)].
Local Notation e := (@coordinate_basis C n).
Local Notation he := (@coordinate_basisP C n).
Local Notation hH := (@standard_hermitian_productP R n).
Local Notation H := (@standard_hermitian_product R n).
Local Notation ideal := (@HolomorphicSetIdeal.value R X NX hNX 0).
Local Notation depth := (@HolomorphicDepth.value R X H hH n e he (dual_basis
  he)).
Local Notation germ := (@set_germ XT 0).
Local Notation V := (@is_holomorphic_variety_germ R X NX hNX 0).
Local Notation join := (@SetGerms.join XT 0).
Local Notation meet := (@SetGerms.meet XT 0).
Local Notation sigma a S := (germ [set x : X | S (a+x)]).
Local Notation dimS := (@holomorphic_set_local_depth R n).
Local Notation hull hI := (@HolomorphicIdealVarietyGerm.value R X NX hNX 0 _
  hI).
Local Notation dimG x := (depth (ideal x)).
Local Notation mono := (@holomorphic_variety_ideal_depth_monotone
  R X H hH n e he (dual_basis he)).

(** Source for [holomorphic_chain_variety_hull]: the germ
    var[idealC gamma_a(spt T)] in Federer 4.2.29, p. 434
    contains the original set germ and has the same
    vanishing ideal. *)
Lemma holomorphic_chain_variety_hull (alpha : G) :
  exists hI : @is_finitely_generated_commutative_ideal A (ideal alpha),
    V (hull hI) /\ set_germ_subset alpha (hull hI) /\
      ideal (hull hI) = ideal alpha.
Proof.
have hNoeth := @finite_holomorphic_germ_ring_noetherian R X NX
  (@holomorphic_coordinate_norm_laws R n) n e 0 he.
have hI := hNoeth (ideal alpha)
  (@holomorphic_set_ideal_ring_laws R X NX hNX 0 alpha).
exists hI; split.
- exact: (@holomorphic_ideal_variety_germ_is_variety R X NX hNX 0 _ _
    (@HolomorphicIdealVarietyGerm.laws R X NX hNX 0 _ hI)).
split.
- exact: (@ideal_variety_germ_contains_vanishing_set R X NX hNX 0
    _ hI alpha (@subset_refl _ _)).
exact: (@HolomorphicIdealVarietyVanishingLaws.vanishing_ideal_variety_recovery
  R X NX hNX 0 alpha hI).
Qed.

(** Source for [holomorphic_chain_variety_union_bound]:
    the dimension rule for sums and differences of chains
    in Federer 4.2.29, p. 434, by the irreducible-component
    dimension result of 3.4.12. *)
Lemma holomorphic_chain_variety_union_bound (alpha beta : G) :
  V alpha -> V beta ->
  (dimG (join alpha beta) <= maxn (dimG alpha) (dimG beta))%N.
Proof.
move=> hA hB.
case: (pselect (alpha = germ set0))=> hA0.
  by rewrite hA0 set_germ_union_commutative set_germ_union_empty leq_maxr.
case: (pselect (beta = germ set0))=> hB0.
  by rewrite hB0 set_germ_union_empty leq_maxl.
have hJ := @holomorphic_variety_germ_union R X NX hNX 0 alpha beta hA hB.
have hJ0 : join alpha beta <> germ set0.
  move=> e; apply: hA0; apply: set_germ_subset_empty.
  by rewrite -e; exact: set_germ_subset_join_left.
have [[gamma [hGamma e]] _] :=
  @federer_3_4_12_14 R n (join alpha beta) hJ hJ0.
have [[[hVar hIrr] _] [hSub _]] :=
  (holomorphic_irreducible_component_membership
    (@HolomorphicIrreducibleComponents.laws R X NX hNX 0 (join alpha beta))
    gamma).1 hGamma.
have hAg := @holomorphic_variety_germ_intersection R X NX hNX 0
  alpha gamma hA hVar.
have hBg := @holomorphic_variety_germ_intersection R X NX hNX 0
  beta gamma hB hVar.
have eg : gamma = join (meet alpha gamma) (meet beta gamma).
  by rewrite -set_germ_distributive set_germ_intersection_commutative hSub.
rewrite e.
case: (hIrr _ _ hAg hBg eg)=> hSame.
- apply: leq_trans (leq_maxl (dimG alpha) (dimG beta)).
  by apply: mono; rewrite /set_germ_subset set_germ_intersection_commutative
  -hSame.
apply: leq_trans (leq_maxr (dimG alpha) (dimG beta)).
by apply: mono; rewrite /set_germ_subset set_germ_intersection_commutative
  -hSame.
Qed.

(** Source for [holomorphic_chain_local_depth_mono]:
    inclusion of the actual current supports gives
    inclusion of their complex hulls, Federer 4.2.29,
    p. 434, by antitonicity of the vanishing ideals. *)
Lemma holomorphic_chain_local_depth_mono (S D : set X) a :
  S `<=` D -> (dimS S a <= dimS D a)%N.
Proof.
move=> hSD; apply: mono; apply: set_germ_subset_from_sets=> x hx.
exact: (@hSD (a+x) hx).
Qed.

(** Source for [holomorphic_chain_local_depth_union]:
    the complex hull of a union of supports in Federer
    4.2.29, p. 434 has depth at most the maximum of the
    two original hull depths. *)
Lemma holomorphic_chain_local_depth_union (S D : set X) a :
  (dimS (S `|` D) a <= maxn (dimS S a) (dimS D a))%N.
Proof.
have [hI [hVI [hSI eI]]] := holomorphic_chain_variety_hull (sigma a S).
have [hJ [hVJ [hDJ eJ]]] := holomorphic_chain_variety_hull (sigma a D).
have hLe : set_germ_subset (sigma a (S `|` D)) (join (hull hI) (hull hJ)).
  change (set_germ_subset (germ ([set x : X | S (a+x)] `|`
      [set x : X | D (a+x)])) (join (hull hI) (hull hJ))).
  rewrite -(set_germ_union_equation (@SetGerms.laws XT 0)).
  exact: set_germ_join_monotone hSI hDJ.
have hMono := @holomorphic_variety_ideal_depth_monotone R X H hH n e he
  (dual_basis he) (sigma a (S `|` D)) (join (hull hI) (hull hJ)) hLe.
have h := holomorphic_chain_variety_union_bound hVI hVJ.
rewrite eI eJ in h.
change (dimG (sigma a (S `|` D)) <=
  maxn (dimG (sigma a S)) (dimG (sigma a D)))%N.
exact: (@leq_trans _ _ _ hMono h).
Qed.

(** Source for [holomorphic_chain_local_depth_agreement]:
    the hull depth in Federer 4.2.29, p. 434 depends only
    on agreement in a neighbourhood of the centre. *)
Lemma holomorphic_chain_local_depth_agreement (S D O : set X) a :
  @open XT O -> O a -> (forall x, O x -> (S x <-> D x)) ->
  dimS S a = dimS D a.
Proof.
move=> hO ha hSame.
pose N := [set x : X | O (a+x)].
have hN : @open XT N.
  exact: (@open_comp XT XT (fun x => a + x) O
    (fun x _ => @real_norm_metric_translate_continuous R
      (restricted_space (ComplexScalars.embed R) X) NX hNX a x) hO).
have hN0 : N 0 by change (O (a+0)); rewrite addr0.
have eSD : sigma a S = sigma a D.
  apply/set_germ_equality_original.
  exists N; split; first exact hN.
  split; first exact hN0.
  apply/seteqP; split=> x.
  - move=> [hx hxN]; split=> //.
    exact: (hSame (a+x) hxN).1 hx.
  move=> [hx hxN]; split=> //.
  exact: (hSame (a+x) hxN).2 hx.
by rewrite /holomorphic_set_local_depth eSD.
Qed.
End HolomorphicChainSupportDepth.
