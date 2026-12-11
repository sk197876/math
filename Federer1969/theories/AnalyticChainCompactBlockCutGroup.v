(** Federer (1969), 4.2.28, pp. 433–434. The original
    analytic block group is closed under analytic open
    cuts, in particular under every open-ball cut used
    to generate compactly supported analytic chains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  RealMetricBackground NormAnalyticUP NormAnalyticOperations
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormBoundedLinearTopology
  CurrentDomain CurrentSpaces CurrentDirac CurrentIntegrationCriterion
  CurrentSlicesUP
  CurrentSupportExtensionality CurrentMeasurableRestriction
  CurrentMeasurableRestrictionWhole CurrentRepresentableLinear
  CurrentFiniteMassRepresentation RectifiableCurrentBasic
  NormalisedCurrentSealed MeasureUP TopologicalGroupUP
  GeneratedAdditiveSubgroupUP GeneratedAdditiveSubgroupSealed
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationIntegralLaws
  SubmanifoldOrientationActionScale AnalyticChainOrientationField
  AnalyticChainBlockEquations AnalyticChainBlockCutGeometry
  AnalyticChainBlockZero AnalyticChainBlockZeroCut AnalyticChainBlockCut
  AnalyticChainCompactBlockUP AnalyticChainCompactBlockGroup
  AnalyticChainSuperlevelCutLinear AnalyticChainCutLocalSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCompactBlockCutGroup.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Variable u : X -> R.
Hypothesis hCont : continuous (u : XT -> real_line_metric R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Analytic := (@norm_analytic R X R^o NX NS hNX hNS).
Hypothesis hAna : Analytic W u.
Local Notation CT m := (@current_space R h2 n W hW m).
Local Notation Rep m := (@is_integration_representable_current R h2 n m W hW).
Local Notation Group m := (@analytic_compact_block_group R h2 n W hW m).
Local Notation Block m := (@is_analytic_compact_block R h2 n m W hW).
Local Notation A := (@current_slice_strict_superlevel R n W u 0).
Local Notation UT := (current_domain R n W).
Local Notation cut m T hT :=
  (@current_measurable_restriction R h2 n m W hW T hT A
    (@current_slice_strict_superlevel_measurable R h2 n W hW u hCont m
      T hT 0)).

(** Source for [analytic_chain_compact_block_positive_cut]:
    the positive analytic cut of each generator in Federer
    4.2.28, p. 433 lies in the same compact block group. *)
Theorem analytic_chain_compact_block_positive_cut m (T : CT m)
    (hT : Rep m T) :
  Block m T -> Group m (cut m T hT).
Proof.
move=> [U [S [b [f [g [hP [hb [hUW [hC [hCU
    [D [c [hD [hc hAct]]]]]]]]]]]]]].
pose C := @connected_component XT S b.
have hG q := @GeneratedAdditiveSubgroup.laws (CT q) (Block q).
case: m f hP D hD T hT hAct=> [|j] f hP D hD T hT hAct.
- have [Q [hA [hSign _]]] :=
    @analytic_zero_block_compact_orientation_current
      R n h2 W hW U S b f g D hP hb hUW hD.
  have hProof : leq0n n = hP.1 := Prop_irrelevance _ _.
  rewrite hProof in hA.
  pose z := @analytic_block_field R h2 n 0%N hP.1 D C.
  have hA' : @is_submanifold_orientation_current R h2 n 0%N W hW C z Q := hA.
  have hScaled := @submanifold_orientation_current_action_scale
    R h2 n 0%N W hW C z Q c hA'.
  have eT := @submanifold_orientation_current_unique R h2 n 0%N W hW C
    (fun x => c*:z x) T (c*:Q) hAct hScaled.
  have hTSign : T = @dirac_current R h2 n W hW b \/
      T = - @dirac_current R h2 n W hW b.
    rewrite eT; case: hc=> ->; first by rewrite scale1r.
    by rewrite scaleN1r; case: hSign=> ->; rewrite ?opprK; [right | left].
  have hbW : W b := @hUW b ((hP.2.2.2.2.1 b).1 hb).1.
  have [hA0 he] :=
    @analytic_zero_block_measurable_cut R h2 n W hW b hbW T hT A hTSign.
  pose hAC := @current_slice_strict_superlevel_measurable R h2 n W hW u
    hCont 0%N T hT 0.
  change (Group 0%N
    (@current_measurable_restriction R h2 n 0%N W hW T hT A hAC)).
  have eProof : hAC = hA0 := Prop_irrelevance _ _.
  rewrite eProof he; case: pselect=> hPoint.
  + apply: (generated_additive_subgroup_contains (hG 0%N)).
    exists U, S, b, f, g, hP; do 4 (split=> //).
    by exists D, c; split=> //; split.
  exact: subgroup_unit (generated_additive_subgroup_subgroup (hG 0%N)).
have [hA0 [I [x [P [hPiece he]]]]] :=
  @analytic_block_positive_cut_current R h2 n j W hW U S b f g
    u hP hb hUW hAna hC hCU D hD c hc T hAct hT.
have hOpenU z := @analytic_block_open_interior R n j.+1 U S f g hP z.
have hUana := @norm_analytic_open_restriction R X R^o NX NS hNX hNS W U u
  hUW hOpenU hAna.
pose S' := [set x | S x /\ u x <> 0].
pose g' z := g z * u z.
have hP' := @analytic_block_presentation_nonzero_cut R n j.+1 U S f g u
  hP hUana.
have eProof : hP.1 = hP'.1 := Prop_irrelevance _ _.
pose hAC := @current_slice_strict_superlevel_measurable R h2 n W hW u
  hCont j.+1 T hT 0.
have hSet : A = (@set_val X W @^-1` [set z | W z /\ 0 < u z]).
  apply/seteqP; split=> z.
  - by move=> hz; split; first exact: set_valP z.
  by move=> [].
have eCut := @current_measurable_restriction_set_congruence
  R h2 n j.+1 W hW T hT _ _ hAC hA0 hSet.
rewrite eCut he.
have hGroup := generated_additive_subgroup_subgroup (hG j.+1).
apply: (big_ind (Group j.+1)).
- exact: subgroup_unit hGroup.
- exact: subgroup_mul hGroup.
move=> i _; apply: (generated_additive_subgroup_contains (hG j.+1)).
have [hx [hK [hKU [hAi _]]]] := hPiece i.
exists U, S', (x i), f, g', hP'.
split=> //; split=> //; split=> //; split=> //.
exists D, c; split=> //; split=> //.
by rewrite eProof in hAi.
Qed.

(** Source for [analytic_chain_compact_group_positive_cut]:
    cut a member of the generated group by linearity and
    apply the finite-block cut of Federer 4.2.28, p. 433
    to each generator. *)
Theorem analytic_chain_compact_group_positive_cut m (T : CT m)
    (hT : Rep m T) :
  Group m T -> Group m (cut m T hT).
Proof.
pose H := [set Q : CT m | Group m Q /\
  forall hQ : Rep m Q, Group m (cut m Q hQ)].
have hGen := @GeneratedAdditiveSubgroup.laws (CT m) (Block m).
have hG := generated_additive_subgroup_subgroup hGen.
have hRep Q (hQ : Group m Q) : Rep m Q.
  have [K hQR] := (@analytic_compact_block_group_analytic_rectifiable
    R h2 n W hW m Q hQ).2.
  exact: current_finite_mass_representation
    (rectifiable_current_finite_mass hQR).
have hLinear c (Q P : CT m) (hQ : Rep m Q) (hP : Rep m P)
    (hL : Rep m (c*:Q+P)) :
    cut m (c*:Q+P) hL = c*:cut m Q hQ + cut m P hP.
  exact: (@analytic_chain_superlevel_cut_linear R h2 n m W hW u
    hCont 0 c Q P hQ hP hL).
have h0 (h0 : Rep m (0 : CT m)) : cut m 0 h0 = 0.
  have hWopen : @open XT W.
    rewrite openE=> x hx.
    exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
  have hNo (x : UT) : A x -> W (set_val x) ->
      ~ @current_support R h2 n W hW m 0 (set_val x).
    move=> _ _ hx.
    exact: ((@current_empty_support_iff_zero R h2 n m W hW (0:CT m)).2
      (erefl 0) _ hx).
  pose h0A := @current_slice_strict_superlevel_measurable R h2 n W hW
    u hCont m 0 h0 0.
  have hFar := @analytic_chain_cut_local_support R h2 n m W hW
    0 h0 A h0A W hWopen hNo.
  apply: (@current_empty_support_iff_zero R h2 n m W hW (cut m 0 h0)).1.
  move=> x hx; have [hxW hnW] := hFar x hx.
  exact: hnW hxW.
have hH : is_subgroup (fun S Q : CT m => S+Q) (fun S=>-S) 0 H.
  constructor.
  - split; first exact: subgroup_unit hG.
    by move=> h; rewrite h0; exact: subgroup_unit hG.
  - move=> Q P [hQ hQcut] [hP hPcut].
    split.
    + exact: (@subgroup_mul (CT m) _ _ _ (Group m) hG Q P hQ hP).
    move=> hL.
    have h := hLinear 1 Q P (@hRep Q hQ) (@hRep P hP).
    rewrite !scale1r in h; rewrite (h hL).
    exact: (@subgroup_mul (CT m) _ _ _ (Group m) hG _ _
      (hQcut (@hRep Q hQ)) (hPcut (@hRep P hP))).
  move=> Q [hQ hQcut]; split.
  - exact: (@subgroup_inv (CT m) _ _ _ (Group m) hG Q hQ).
  move=> hN.
  have hZ := @represented_current_zero R h2 n m W hW.
  have h := hLinear (-1) Q 0 (@hRep Q hQ) hZ.
  rewrite !scaleN1r !addr0 in h.
  rewrite (h hN) h0 addr0.
  exact: (@subgroup_inv (CT m) _ _ _ (Group m) hG _
    (hQcut (@hRep Q hQ))).
have hDH : Block m `<=` H.
  move=> Q hQ; split.
  - exact: (@generated_additive_subgroup_contains (CT m) _ _ hGen Q hQ).
  move=> hRep'; exact: analytic_chain_compact_block_positive_cut hRep' hQ.
move=> h.
have hT' := @generated_additive_subgroup_least _ _ _ hGen H hH hDH T h.
exact: hT'.2 hT.
Qed.
End AnalyticCompactBlockCutGroup.
