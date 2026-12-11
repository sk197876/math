(** Federer (1969), 4.2.28, p. 433. The analytic hull of a
    germ disjoint from a cutoff variety loses dimension on
    intersection with that variety. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  FiniteCoordinates FiniteDualDimension
  SetGermUP SetGermSealed SetGermBoundary SetGermOrder SetGermLaws
  SetGermBooleanOrder SetGermAvoidUnionPiece AnalyticGermRing
  GermVanishingSealed SetGermFiniteUnion
  CommutativeIdealUP
  AnalyticDepthSealed AnalyticVarietyGermUP AnalyticVarietyGermBooleanClosure
  IdealVarietyGermUP IdealVarietyGermSealed IdealVarietyVanishingLaws
  AnalyticHullMinimality AnalyticComponentComplement
  IrreducibleGermCoverUP IrreducibleComponentsUP
  IrreducibleComponentsSealed IrreducibleComponentsLaws
  AnalyticGermNoetherian NoetherianIrreducibleComponents
  AnalyticIrreducibleUnionBound Federer348ComponentDimension
  Federer348StrictDimension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockGermIntersection.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation G := (@set_germ_space XT 0).
Local Notation A := [the comNzRingType of (@analytic_germ_ring R X NX hNX 0)].
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation dual := (dual_basis he).
Local Notation ideal := (@AnalyticSetIdeal.value R X NX hNX 0).
Local Notation depth := (@AnalyticDepth.value R X B hB n e he dual).
Local Notation dimG x := (depth (ideal x)).
Local Notation variety := (@is_analytic_variety_germ R X NX hNX 0).
Local Notation Components := (@IrreducibleComponents.value R X NX hNX 0).
Local Notation hull hI := (@IdealVarietyGerm.value R X NX hNX 0 _ hI).
Local Notation germ := (@set_germ XT 0).
Local Notation meet := (@SetGerms.meet XT 0).
Local Notation join := (@SetGerms.join XT 0).

(** Source for [analytic_block_hull_components_avoid_cutoff]:
    no irreducible component of the original analytic hull of
    the block germ lies in the cutoff variety, Federer 4.2.28,
    p. 433, from disjointness and minimality of the hull. *)
Lemma analytic_block_hull_components_avoid_cutoff (sigma w alpha : G)
    (hI : @is_finitely_generated_commutative_ideal A (ideal sigma)) :
  Components (hull hI) alpha -> meet sigma w = germ set0 ->
  ~ set_germ_subset alpha w.
Proof.
move=> hComp hZero hBad.
pose v := hull hI.
have hV : variety v :=
  @ideal_variety_germ_is_variety R X NX hNX 0 _ v
    (@IdealVarietyGerm.laws R X NX hNX 0 _ hI).
have [omega [hOmega [eV hNot]]] := @analytic_component_complement R n v alpha
  hV hComp.
have hSub : set_germ_subset sigma v :=
  @set_germ_in_variety_of_its_ideal R X NX hNX 0 sigma hI.
have hIsect : meet sigma alpha = germ set0.
  apply: set_germ_subset_empty.
  rewrite -hZero; apply: set_germ_subset_meet_bound.
  - exact: set_germ_meet_subset_left.
  exact: set_germ_subset_transitive
    (set_germ_meet_subset_right sigma alpha) hBad.
have hEmptyL eta : join (germ set0) eta = eta
  by rewrite set_germ_union_commutative set_germ_union_empty.
have hCovered : set_germ_subset sigma (join (join (germ set0) alpha) omega).
  by rewrite hEmptyL -eV.
have hAvoid := @set_germ_avoid_union_piece XT 0 sigma (germ set0) alpha omega
  hCovered hIsect.
rewrite hEmptyL in hAvoid.
have hHull := @analytic_hull_minimality R X NX hNX 0 sigma omega hI
  hOmega hAvoid.
have hInside := (irreducible_component_membership
  (@IrreducibleComponents.laws R X NX hNX 0 v) alpha).1 hComp.
exact: hNot (set_germ_subset_transitive hInside.2.1 hHull).
Qed.

(** Source for [analytic_block_hull_cut_dimension]: the strict
    dimension inequality for the analytic hull intersected with
    the cutoff zero germ, Federer 4.2.28, p. 433. This applies
    3.4.8(14), (15) to the genuine irreducible components. *)
Theorem analytic_block_hull_cut_dimension (sigma w : G)
    (hI : @is_finitely_generated_commutative_ideal A (ideal sigma)) :
  variety w -> meet sigma w = germ set0 ->
  let v := hull hI in
  meet v w = germ set0 \/ (dimG (meet v w) < dimG v)%N.
Proof.
move=> hW hEmpty v.
pose beta := meet v w.
case: (pselect (beta = germ set0)) => hBEmpty; first by left.
right.
have hV : variety v :=
  @ideal_variety_germ_is_variety R X NX hNX 0 _ v
    (@IdealVarietyGerm.laws R X NX hNX 0 _ hI).
have hBeta : variety beta := analytic_variety_germ_intersection hV hW.
have hBetaV : set_germ_subset beta v := set_germ_meet_subset_left v w.
have hNEV : v <> germ set0.
  move=> eV; apply: hBEmpty; apply: set_germ_subset_empty.
  by rewrite -eV.
have [[gamma [hGamma eDim]] _] :=
  @federer_3_4_8_14 R n beta hBeta hBEmpty.
have hGammaData := (irreducible_component_membership
  (@IrreducibleComponents.laws R X NX hNX 0 beta) gamma).1 hGamma.
have hGammaV := set_germ_subset_transitive hGammaData.2.1 hBetaV.
have hNoeth := @finite_analytic_germ_ring_noetherian R X NX hNX n e 0 he.
have [_ [[F [hCover eF]] _]] :=
  @noetherian_irreducible_component_decomposition R X NX hNX 0 v hNoeth hV.
have hUnion := irreducible_germ_cover_union hCover.
have hMembers alpha (ha : alpha \in F) : variety alpha :=
  (irreducible_germ_cover_members hCover ha).1.1.
have hGammaUnion : set_germ_subset gamma (@set_germ_finite_union XT 0 F)
  by rewrite hUnion.
have [alpha [ha hGammaAlpha]] := @irreducible_variety_finite_union_bound
  R X NX hNX 0 gamma F hGammaData.1 hMembers hGammaUnion.
have hAlpha : Components v alpha by rewrite eF.
have hAlphaData := (irreducible_component_membership
  (@IrreducibleComponents.laws R X NX hNX 0 v) alpha).1 hAlpha.
have hDifferent : alpha <> gamma.
  move=> eA; apply: (@analytic_block_hull_components_avoid_cutoff
    sigma w alpha hI hAlpha hEmpty).
  rewrite eA.
  exact: set_germ_subset_transitive hGammaData.2.1
    (set_germ_meet_subset_right v w).
have hStrict := @federer_3_4_8_15 R n alpha gamma hAlphaData.1
  hGammaData.1.1.1 hGammaData.1.2 hGammaAlpha hDifferent.
have hDimAlpha := (@federer_3_4_8_14 R n v hV hNEV).2.1 alpha hAlpha.
change (dimG beta < dimG v)%N.
by rewrite eDim; exact: leq_trans hStrict hDimAlpha.
Qed.
End AnalyticChainBlockGermIntersection.
