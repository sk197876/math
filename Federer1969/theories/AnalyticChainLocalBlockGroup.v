(** Federer (1969), 4.2.28, pp. 433–434. The local
    representatives belong to the actual compact block
    subgroup, hence all analytic chains are locally rectifiable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  NormBoundedLinearTopology CurrentSpaces CurrentDirac CurrentAboveDimension
  CurrentSupportExtensionality CurrentBoundary IntegralCurrentClassesUP
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticPoint
  TopologicalGroupUP GeneratedAdditiveSubgroupUP GeneratedAdditiveSubgroupSealed
  AnalyticChainUP AnalyticChainOrientationField AnalyticChainBlockOrientation
  AnalyticChainBlockZero AnalyticChainBlockTranslation
  AnalyticChainStratumCalculus
  AnalyticChainCompactBlockUP AnalyticChainCompactBlockGroup
  AnalyticChainLocalDecomposition AnalyticChainLocalZeroCoefficient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticLocalBlockGroup.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation shift := (@analytic_block_translate_set R n).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT m := (@current_space R h2 n W hW m).
Local Notation spt m := (@current_support R h2 n W hW m).
Local Notation Group m := (@analytic_compact_block_group R h2 n W hW m).
Local Notation Block m := (@is_analytic_compact_block R h2 n m W hW).
Local Notation Ana m := (@is_analytic_chain R h2 n W hW m).
Local Notation ball a r := ([set x : X | NX (x-a) < r]).

(** Source for [analytic_chain_dirac_in_block_group]: the
    generating block at a degree-zero support point in
    Federer 4.2.28, p. 434 is the actual unit point current. *)
Lemma analytic_chain_dirac_in_block_group a :
  W a -> Group 0%N (@dirac_current R h2 n W hW a).
Proof.
move=> ha.
have hWopen : @open XT W.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
have hShiftW := @analytic_block_translate_open R n a W hWopen.
have ha0 : shift a W 0 by change (W (a+0)); rewrite addr0.
have hZero := @functional_analytic_point R n (shift a W) hShiftW ha0.
have [f [g hD]] := (@functional_analytic_presentation_exists R n 0%N
  (shift a W) [set 0]).1 hZero.
have hP := @analytic_chain_stratum_translate_presentation R n 0%N
  (shift a W) [set 0] f g (-a) hD.
have eW : shift (-a) (shift a W) = W.
  apply: funext=> x; change (W (a+(-a+x)) = W x).
  by rewrite addrA addrN add0r.
have eP : shift (-a) [set 0] = [set a].
  apply/seteqP; split=> x.
  - change (-a+x=0 -> x=a).
    move=> e; have h := congr1 (fun y : X => a+y) e.
    by rewrite addrA addrN add0r addr0 in h.
  by move=> ->; change (-a+a=0); rewrite addNr.
rewrite eW eP in hP.
pose f' i x := f i (-a+x).
pose g' x := g (-a+x).
have hP' : @is_functional_analytic_presentation R n 0%N
    W [set a] f' g' := hP.
have haS : [set a] a := erefl a.
have [D hDiff] := @analytic_block_presentation_differentials
  R n 0%N W [set a] f' g' hP'.
have [Q [hAct [hSign _]]] :=
  @analytic_zero_block_compact_orientation_current
    R n h2 W hW W [set a] a f' g' D hP' haS (@subset_refl _ _) hDiff.
have hProof : leq0n n = hP'.1 := Prop_irrelevance _ _.
rewrite hProof in hAct.
have hS' := (@functional_analytic_presentation_exists R n 0%N W [set a]).2
  (ex_intro _ f' (ex_intro _ g' hP')).
have eC := @analytic_zero_block_component_singleton R n W [set a] a hS' haS.
have hCl : @closure XT (@connected_component XT [set a] a) = [set a].
  rewrite eC; apply/seteqP; split; last exact: subset_closure.
  exact: accessible_closed_set1
    (hausdorff_accessible (@metric_hausdorff R XT)) a.
have hQ : Block 0%N Q.
  exists W, [set a], a, f', g', hP'.
  split; first exact haS.
  split; first exact: subset_refl.
  rewrite hCl; split; first exact: compact_set1.
  split; first by move=> x ->.
  exists D, 1; split=> //; split; first by left.
  have eField : (fun x : set_type
      (@connected_component XT [set a] a : set XT) =>
    (1:R) *: @analytic_block_field R h2 n 0%N hP'.1 D
      (@connected_component XT [set a] a) x) =
    @analytic_block_field R h2 n 0%N hP'.1 D
      (@connected_component XT [set a] a).
    by apply: funext=> x; rewrite scale1r.
  by rewrite eField.
have hGen := @GeneratedAdditiveSubgroup.laws (CT 0%N) (Block 0%N).
have hG : Group 0%N Q := @generated_additive_subgroup_contains
  (CT 0%N) (Block 0%N) _ hGen Q hQ.
case: hSign hG=> -> // hG.
have hInv := @subgroup_inv (CT 0%N) _ _ _ (Group 0%N)
  (generated_additive_subgroup_subgroup hGen) _ hG.
by rewrite opprK in hInv.
Qed.

(** Source for [analytic_chain_local_block_group]:
    the local block sum in Federer 4.2.28, p. 434 on an
    original open ball, including degree zero. *)
Theorem analytic_chain_local_block_group m (T : CT m) a :
  Ana m T -> spt m T a ->
  exists (r : R) (Q : CT m), 0 < r /\ ball a r `<=` W /\
    Group m Q /\ spt m (T-Q) `<=` W `\` ball a r.
Proof.
case: m T=> [|j] T hT ha.
- have [O [k [hO [haO [hOW hCompare]]]]] :=
    @federer_4_2_28_local_decomposition_zero R h2 n W hW T a hT ha.
  have hInt : norm_domain_interior NX O a.
    apply: (@norm_domain_interior_neighbourhood R X NX hNX O a).2.
    exact: open_nbhs_nbhs (conj hO haO).
  have [r [hr hR]] := hInt.
  have hBall : ball a r `<=` O.
    move=> x hx.
    have h := hR (x-a) hx; by rewrite addrC subrK in h.
  pose D := @dirac_current R h2 n W hW a.
  have hG := @analytic_chain_dirac_in_block_group a ha.1.
  exists r, (k%:~R *: D); split=> //.
  split; first exact: subset_trans hBall hOW.
  split.
  + exact: (@analytic_compact_block_group_integer_scale R h2 n W hW 0%N D k hG).
  move=> x hx; have [hxW hn] := @hCompare x hx.
  split=> //; move=> hxA; exact: hn (@hBall x hxA).
case: (leqP j.+1 n)=> hDim.
- have [r [hr [hRW [I [P [k [hB hCompare]]]]]]] :=
    @federer_4_2_28_local_decomposition_positive R h2 n j W hW T a hDim hT ha.
  exists r, (\sum_i (k i)%:~R *: P i); split=> //; split=> //; split=> //.
  have hGen := @GeneratedAdditiveSubgroup.laws (CT j.+1) (Block j.+1).
  have hG := generated_additive_subgroup_subgroup hGen.
  apply: (big_ind (Group j.+1)).
  + exact: subgroup_unit hG.
  + exact: subgroup_mul hG.
  move=> i _; apply: analytic_compact_block_group_integer_scale.
  exact: (@generated_additive_subgroup_contains (CT j.+1) _ _ hGen _ (hB i).1).
have e := @current_above_dimension R h2 n j.+1 hDim W hW T.
exfalso; exact: ((@current_empty_support_iff_zero R h2 n j.+1 W hW T).2 e a ha).
Qed.

(** Source for [federer_4_2_28_locally_rectifiable]:
    Federer 4.2.28, p. 434, every analytic chain is
    locally rectifiable on the original open domain. *)
Theorem federer_4_2_28_locally_rectifiable m (T : CT m) :
  Ana m T -> @is_locally_rectifiable_current R h2 n W hW m T.
Proof.
move=> hT x hx.
case: (pselect (spt m T x))=> hxT.
- have [r [Q [hr [hRW [hQ hCompare]]]]] :=
    analytic_chain_local_block_group hT hxT.
  exists Q; split.
  + exact: (@analytic_compact_block_group_analytic_rectifiable
      R h2 n W hW m Q hQ).2.
  move=> h; have hn := (@hCompare x h).2.
  by apply: hn; change (NX (x-x)<r); rewrite subrr (real_seminorm_zero hNX.1).
exists 0; split; last by rewrite subr0.
have hGen := @GeneratedAdditiveSubgroup.laws (CT m) (Block m).
have hQ := subgroup_unit (generated_additive_subgroup_subgroup hGen).
exact: (@analytic_compact_block_group_analytic_rectifiable
  R h2 n W hW m 0 hQ).2.
Qed.
End AnalyticLocalBlockGroup.
