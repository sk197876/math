(** Federer (1969), 4.2.28, p. 433: "The m dimensional analytic chains in
    W form a subgroup of F_m^loc(W), because
      dim(alpha u beta) = sup{dim alpha, dim beta} for alpha, beta in
      V_a(R^n)."
    With dimension expressed by ideal depth (see AnalyticChainUP.v), the
    displayed formula is [analytic_chain_variety_union_depth] (the
    inequality <= is the part used; >= is 3.4.8(14) monotonicity).  It
    is applied to alpha = var[ideal gamma_a(spt T)] and beta = var[ideal
    gamma_a(spt S)], using spt(T + S) c spt T u spt S (4.1.7, p. 356),
    the containment gamma_a(A) c var[ideal gamma_a(A)] and the recovery
    ideal var[ideal gamma_a(A)] = ideal gamma_a(A) of 3.4.5, p. 320.  At
    a point outside spt S the germ of spt(T + S) lies in that of spt T. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  FiniteDualDimension EuclideanInnerProduct MetricClosedBalls
  TopologicalGroupUP FunctionalSupportUP CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentSupportLinearUnion
  IntegralCurrentClassesUP IntegralCurrentLocalClasses
  SetGermUP SetGermSealed SetGermLaws SetGermOrder SetGermBooleanOrder
  AnalyticGermRing CommutativeIdealUP GermVanishingSealed GermVanishingIdeal
  AnalyticGermNoetherian AnalyticVarietyGermUP AnalyticVarietyGermBooleanClosure
  AnalyticIrreducibleGermUP IrreducibleComponentsUP IrreducibleComponentsSealed
  IdealVarietyGermUP IdealVarietyGermSealed IdealVarietyVanishingLaws
  AnalyticDepthSealed AnalyticIdealDepthMonotonicity
  Federer348ComponentDimension AnalyticSetLocalDepth
  FlatChainLocalisationOpen AnalyticChainUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AnalyticChainDepthUnion.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation T := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation G := (@set_germ_space T 0).
Local Notation germ := (@set_germ T 0).
Local Notation join := (@SetGerms.join T 0).
Local Notation meet := (@SetGerms.meet T 0).
Local Notation ideal := (@AnalyticSetIdeal.value R X NX hNX 0).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation depth :=
  (@AnalyticDepth.value R X B hB n e he (dual_basis he)).
Local Notation V sigma := (@is_analytic_variety_germ R X NX hNX 0 sigma).
Local Notation dimvar S a := (@analytic_set_local_depth R n S a).

(** Source for [analytic_chain_empty_germ_subset]: supporting lemma for
    Federer 4.2.28, p. 433: the empty germ is contained in every set germ
    (3.4.5, p. 320). *)
Lemma analytic_chain_empty_germ_subset (alpha : G) :
  set_germ_subset (germ set0) alpha.
Proof.
have [S <-] := @set_germ_has_representative T 0 alpha.
exact: set_germ_subset_from_sets.
Qed.

(** Source for [analytic_chain_variety_union_depth]: Federer 4.2.28,
    p. 433, "dim(alpha u beta) = sup{dim alpha, dim beta} for alpha,
    beta in V_a(R^n)", the inequality <=, with dim = depth of the ideal
    (3.4.8(3), p. 326).  For nonempty alpha, beta an irreducible
    component gamma of alpha u beta has the dimension of alpha u beta
    (3.4.8(14), p. 328); as gamma = (gamma n alpha) u (gamma n beta),
    irreducibility gives gamma c alpha or gamma c beta. *)
Lemma analytic_chain_variety_union_depth (alpha beta : G) :
  V alpha -> V beta ->
  (depth (ideal (join alpha beta)) <=
    maxn (depth (ideal alpha)) (depth (ideal beta)))%N.
Proof.
move=> hA hBeta.
case: (pselect (alpha = germ set0))=> hA0.
  by rewrite hA0 set_germ_union_commutative set_germ_union_empty leq_maxr.
case: (pselect (beta = germ set0))=> hB0.
  by rewrite hB0 set_germ_union_empty leq_maxl.
have hJ := @analytic_variety_germ_union R X NX hNX 0 alpha beta hA hBeta.
have hJ0 : join alpha beta <> germ set0.
  move=> hEmpty; apply: hA0.
  apply: set_germ_subset_antisymmetric; last first.
    exact: analytic_chain_empty_germ_subset.
  rewrite -hEmpty; exact: set_germ_subset_join_left.
have [[gamma [hC ->]] _] := @federer_3_4_8_14 R n (join alpha beta) hJ hJ0.
have [[[hGV hGirr] _] [hGsub _]] := (irreducible_component_membership
  (@IrreducibleComponents.laws R X NX hNX 0 (join alpha beta)) gamma).1 hC.
have eG : gamma = join (meet alpha gamma) (meet beta gamma).
  by rewrite -set_germ_distributive set_germ_intersection_commutative hGsub.
have hAG := @analytic_variety_germ_intersection R X NX hNX 0 alpha gamma hA
  hGV.
have hBG := @analytic_variety_germ_intersection R X NX hNX 0 beta gamma
  hBeta hGV.
have hMono := @analytic_variety_ideal_depth_monotone R X B hB n e he
  (dual_basis he).
case: (hGirr _ _ hAG hBG eG)=> hSame.
- apply: leq_trans (leq_maxl _ (depth (ideal beta))).
  apply: hMono; rewrite /set_germ_subset set_germ_intersection_commutative.
  by rewrite -hSame.
- apply: leq_trans (leq_maxr (depth (ideal alpha)) _).
  apply: hMono; rewrite /set_germ_subset set_germ_intersection_commutative.
  by rewrite -hSame.
Qed.

(** Source for [analytic_chain_local_depth_union]: Federer 4.2.28,
    p. 433, the union formula applied to germs of arbitrary sets:
    dim var[ideal gamma_a(A u B)] <= sup{dim var[ideal gamma_a(A)],
    dim var[ideal gamma_a(B)]}, because gamma_a(A u B) c var[ideal
    gamma_a(A)] u var[ideal gamma_a(B)] and ideal var(ideal sigma) =
    ideal sigma (3.4.5, p. 320). *)
Lemma analytic_chain_local_depth_union (S1 S2 : set X) (a : X) :
  (dimvar (S1 `|` S2) a <= maxn (dimvar S1 a) (dimvar S2 a))%N.
Proof.
rewrite /analytic_set_local_depth.
pose s1 := germ [set x | S1 (a + x)].
pose s2 := germ [set x | S2 (a + x)].
have eU : germ [set x | (S1 `|` S2) (a + x)] = join s1 s2.
  by rewrite (set_germ_union_equation (@SetGerms.laws T 0)).
have hI1 := @finite_analytic_germ_ring_noetherian R X NX hNX n e 0 he
  (ideal s1) (@analytic_set_ideal_ring_laws R X NX hNX 0 s1).
have hI2 := @finite_analytic_germ_ring_noetherian R X NX hNX n e 0 he
  (ideal s2) (@analytic_set_ideal_ring_laws R X NX hNX 0 s2).
pose v1 := @IdealVarietyGerm.value R X NX hNX 0 (ideal s1) hI1.
pose v2 := @IdealVarietyGerm.value R X NX hNX 0 (ideal s2) hI2.
have hV1 : V v1 := @ideal_variety_germ_is_variety R X NX hNX 0 _ v1
  (@IdealVarietyGerm.laws R X NX hNX 0 _ hI1).
have hV2 : V v2 := @ideal_variety_germ_is_variety R X NX hNX 0 _ v2
  (@IdealVarietyGerm.laws R X NX hNX 0 _ hI2).
have hs1 := @set_germ_in_variety_of_its_ideal R X NX hNX 0 s1 hI1.
have hs2 := @set_germ_in_variety_of_its_ideal R X NX hNX 0 s2 hI2.
have hr1 := @vanishing_ideal_variety_recovery R X NX hNX 0 s1 hI1.
have hr2 := @vanishing_ideal_variety_recovery R X NX hNX 0 s2 hI2.
rewrite eU.
apply: leq_trans (@analytic_variety_ideal_depth_monotone R X B hB n e he
  (dual_basis he) _ _ (set_germ_join_monotone hs1 hs2)) _.
have hU := analytic_chain_variety_union_depth hV1 hV2.
by rewrite hr1 hr2 in hU.
Qed.

(** Source for [analytic_chain_local_depth_local]: supporting lemma for
    Federer 4.2.28, p. 433: the germ of a set at a depends only on the
    set near a (3.4.5, p. 319), hence so does dim var[ideal gamma_a]
    (monotone by 3.4.8(14)). *)
Lemma analytic_chain_local_depth_local (S1 S2 : set X) (a : X) (r : R) :
  0 < r -> (forall x, S1 x -> NX (x - a) < r -> S2 x) ->
  (dimvar S1 a <= dimvar S2 a)%N.
Proof.
move=> hr hS.
apply: (@analytic_variety_ideal_depth_monotone R X B hB n e he
  (dual_basis he)).
apply/set_germ_subset_original.
exists [set x : X | NX x < r]; split.
  have hSame : [set x : real_norm_metric_space hNX | NX x < r] =
      [set x : real_norm_metric_space hNX |
        @mdist R [the metricType R of real_norm_metric_space hNX] (0 : X) x
          < r].
    apply: funext=> x.
    change (is_true (NX x < r) = is_true (NX (0 - x) < r)).
    by rewrite sub0r inner_normN.
  rewrite hSame; exact: metric_open_ball_open.
split.
  by rewrite /= (real_seminorm_zero hNX.1).
move=> x hx hxr; apply: hS hx _.
by rewrite addrC addKr.
Qed.
End AnalyticChainDepthUnion.

Section AnalyticChainGroup.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C m := (@current_space R h2 n W hW m).
Local Notation spt m T := (@current_support R h2 n W hW m T).
Local Notation bd m T := (@current_boundary R h2 n m W hW T).
Local Notation dimvar S a := (@analytic_set_local_depth R n S a).

(** Source for [analytic_chain_support_sum]: Federer 4.2.28, p. 433,
    "form a subgroup ... because dim(alpha u beta) = sup{dim alpha,
    dim beta}": if dim var[ideal gamma_a(spt T)] <= d for a in spt T
    and likewise for S, then likewise for T + S. *)
Lemma analytic_chain_support_sum p (d : nat) (T S : C p) :
  (forall a, spt p T a -> (dimvar (spt p T) a <= d)%N) ->
  (forall a, spt p S a -> (dimvar (spt p S) a <= d)%N) ->
  forall a, spt p (T + S) a -> (dimvar (spt p (T + S)) a <= d)%N.
Proof.
move=> hT hS a ha.
have hSub : spt p (T + S) `<=` spt p T `|` spt p S.
  by rewrite -{1}[T]scale1r; exact: current_support_linear_union.
have hWa : W a := ha.1.
case: (pselect (spt p T a))=> hTa; case: (pselect (spt p S a))=> hSa.
- apply: leq_trans (analytic_chain_local_depth_local (r := 1) ltr01
    (fun x hx _ => hSub x hx)) _.
  apply: leq_trans (analytic_chain_local_depth_union _ _ _) _.
  by rewrite geq_max hT // hS.
- have [r [hr hBall]] := @flat_chain_localisation_open_ball_complement R h2
    n W hW p S a hWa hSa.
  apply: leq_trans (hT a hTa).
  apply: (analytic_chain_local_depth_local hr)=> x hx hxr.
  by case: (hSub x hx)=> // hxS; exfalso; exact: hBall x hxr hxS.
- have [r [hr hBall]] := @flat_chain_localisation_open_ball_complement R h2
    n W hW p T a hWa hTa.
  apply: leq_trans (hS a hSa).
  apply: (analytic_chain_local_depth_local hr)=> x hx hxr.
  by case: (hSub x hx)=> // hxT; exfalso; exact: hBall x hxr hxT.
- by case: (hSub a ha).
Qed.

(** Source for [federer_4_2_28_subgroup]: Federer 4.2.28, p. 433, "The
    m dimensional analytic chains in W form a subgroup of F_m^loc(W)". *)
Theorem federer_4_2_28_subgroup m :
  is_subgroup (fun T S : C m => T + S) (fun T => - T) 0
    (@is_analytic_chain R h2 n W hW m).
Proof.
have hIF := @locally_integral_flat_current_subgroup R h2 n m W hW.
split.
- exact: analytic_chain_zero.
- move=> T S [hT1 hT2 hT3] [hS1 hS2 hS3]; split.
  + exact: subgroup_mul hIF _ _ hT1 hS1.
  + exact: analytic_chain_support_sum.
  case: m T S hIF hT1 hT2 hT3 hS1 hS2 hS3=> [|j] //= T S _ _ _ hT3 _ _ hS3.
  rewrite linearD /=.
  exact: analytic_chain_support_sum.
- exact: analytic_chain_negate.
Qed.

(** Source for [federer_4_2_28_subset]: Federer 4.2.28, p. 433, "a
    subgroup of F_m^loc(W)": every m dimensional analytic chain in W
    belongs to F_m^loc(W). *)
Lemma federer_4_2_28_subset m (T : C m) :
  @is_analytic_chain R h2 n W hW m T ->
  @is_locally_integral_flat_current R h2 n W hW m T.
Proof. by case. Qed.
End AnalyticChainGroup.
