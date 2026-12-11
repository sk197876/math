(** Federer (1969), 4.2.28, p. 434. Every positive-degree
    analytic chain agrees near each support point with a
    finite integer combination of compact analytic blocks. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness MetricClosedBalls FiniteAnalyticVarietyUP
  CurrentSpaces CurrentBoundary IntegralCurrentClassesUP
  FunctionalAnalyticSubmanifoldUP AnalyticFiniteStratificationUP
  HausdorffMeasure AnalyticChainUP AnalyticChainOrientationField
  AnalyticChainCompactBlockUP AnalyticChainBlockTranslation
  AnalyticChainStratumCalculus AnalyticChainLocalStrata
  AnalyticChainLocalRegularPieces AnalyticChainLocalStratumAssembly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticLocalDecomposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hB).
Local Notation shift := (@analytic_block_translate_set R n).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation sptB T := (@current_support R h2 n W hW j
  (@current_boundary R h2 n j W hW T)).
Local Notation Rect := (@is_rectifiable_current R h2 n W hW m).
Local Notation Block := (@is_analytic_compact_block R h2 n m W hW).
Local Notation ball a r := ([set x : X | NX (x - a) < r]).
Local Notation zeroBall r := ([set x : X | NX x < r]).

(** Source for [analytic_chain_norm_ball_open]:
    the balls used in Federer 4.2.28, p. 434 are open
    in the original Euclidean norm metric. *)
Lemma analytic_chain_norm_ball_open a r : @open XT (ball a r).
Proof.
have e : ball a r = [set x : XT | @mdist R [the metricType R of XT] a x < r].
  apply: funext=> x.
  change (is_true (NX (x-a) < r) = is_true (NX (a-x) < r)).
  by rewrite -opprB (real_seminorm_negate hNX.1).
by rewrite e; exact: metric_open_ball_open.
Qed.

(** Source for [federer_4_2_28_local_decomposition_positive]:
    the genuine local comparison at each support point in
    Federer 4.2.28, p. 434, with the corrected removal of
    later boundary strata before picking components. *)
Theorem federer_4_2_28_local_decomposition_positive (T : CT) (a : X) :
  (m <= n)%N -> @is_analytic_chain R h2 n W hW m T -> spt T a ->
  exists r : R, 0 < r /\ ball a r `<=` W /\
  exists (I : finType) (P : I -> CT) (k : I -> int),
    (forall i, Block (P i) /\ Rect (P i)) /\
    spt (T - \sum_i (k i)%:~R *: P i) `<=` W `\` ball a r.
Proof.
move=> hmn hT ha.
have [hTIF _ _] := hT.
have [alpha [beta [d [U0 [S0 [mu [V [S [G [rho
    [hd [hRho [hVar0 [hS hSmall]]]]]]]]]]]]]] :=
  @analytic_chain_local_strata_at_support R h2 n j W hW T a hT ha.
pose r := (0 + rho) / 2.
have [hr hR] := midf_lt hRho.
have [hClosed [hSupport [hBoundary [hNull0 [hNullG hStrat]]]]]
  := hSmall r hr hR.
pose U := zeroBall r.
pose S' (i : 'I_mu) := U `&` S i.
pose G' (i : 'I_mu) := U `&` G i.
have hU : @open XT U.
  have h := @analytic_chain_norm_ball_open (0 : X) r.
  have e : ball (0 : X) r = U.
    by apply: funext=> x; change (is_true (NX (x-0) < r)=U x); rewrite subr0.
  by rewrite e in h.
have hUU0 : U `<=` U0.
  move=> x hx; exact: (@hClosed x (ltW hx)).2.
have hHN0 : @hausdorff_measure R IT m (U `&` S0) = 0%E.
  by rewrite setIC.
have hHNG (i : 'I_mu) : @hausdorff_measure R IT m (G' i) = 0%E.
  by rewrite /G' setIC.
have [dim [hDim [L [O [hLU [hNull [hL0 [hLO
    [hLG [hLsmall hTop]]]]]]]]]] :=
  @analytic_chain_local_regular_pieces R n m mu U0 S0 U S' G'
    alpha beta d hStrat hU hUU0 hd hVar0 hHN0 hHNG.
pose J := [the finType of {i : 'I_mu | dim i == m}].
pose Sreg (i : 'I_mu) := S' i `&` (U `\` L).
have hReg i : dim i = m ->
    @is_functional_analytic_submanifold R n m U (Sreg i) /\
    @open XT (O i) /\ O i `<=` (U `\` L) /\
    Sreg i = O i `&` @closure XT (S' i) /\
    (forall k, k <> i -> (O i `&` S' k) = set0).
  move=> hi.
  have [hFun [hOpen [hOsub [eReg [hApart e]]]]] := hTop i hi.
  by rewrite /Sreg -e; do 4 (split=> //).
pose W' := shift (-a) U.
pose N0 := shift (-a) L.
pose M (i : J) := shift (-a) (Sreg (val i)).
pose P (i : J) := shift (-a) (O (val i)).
have hCancel x : a + (-a+x) = x by rewrite addrA addrN add0r.
have hNeg x : -a+x = x-a by rewrite addrC.
have hW' : W' `<=` W.
  move=> x hx; have hx' : U (-a+x) := hx.
  have h := (@hClosed (-a+x) (ltW hx')).1.
  by change (W (a+(-a+x))) in h; rewrite hCancel in h.
pose s := (0+r) / 2.
have [hs hsr] := midf_lt hr.
have hK : [set x : X | NX (x-a) <= s] `<=` W'.
  move=> x hx; change (NX (-a+x) < r).
  by rewrite hNeg; exact: le_lt_trans hx hsr.
have hBallW : ball a s `<=` W.
  move=> x hx; exact: (@hW' x (@hK x (ltW hx))).
have hNullN : @hausdorff_measure R IT m N0 = 0%E.
  by rewrite /N0 analytic_block_translate_hausdorff.
have hxBall x : ball a s x -> U (-a+x).
  move=> hx; rewrite /U hNeg; exact: lt_trans hx hsr.
have hCover x : spt T x -> U (-a+x) ->
    S0 (-a+x) \/ (\bigcup_i S' i) (-a+x).
  move=> hxT hxU.
  have hT' : shift a (spt T) (-a+x).
    by change (spt T (a+(-a+x))); rewrite hCancel.
  have [h0 | [i _ hi]] := @hSupport (-a+x) (conj hT' hxU).
  - by left.
  right; exists i=> //; by split.
have hMSpt : (spt T `&` ball a s) `<=` N0 `|` (\bigcup_i M i).
  move=> x [hxT hxB].
  have hxU := hxBall x hxB.
  case: (pselect (L (-a+x)))=> hxL; first by left.
  have [hx0 | [i _ hxI]] := hCover x hxT hxU.
  - exfalso; exact: hxL (@hL0 (-a+x) (conj hxU hx0)).
  have hi : dim i == m.
    rewrite eqn_leq (hDim i).1 andTb.
    case: (leqP m (dim i))=> // hlt.
    exfalso; exact: hxL (@hLsmall i hlt (-a+x) hxI).
  right; by exists (Sub i hi).
have hDisj i i' x : M i x -> M i' x -> i = i'.
  move=> hx hy; apply: val_inj.
  have hx' : Sreg (val i) (-a+x) := hx.
  have hy' : Sreg (val i') (-a+x) := hy.
  exact: (@analytic_chain_strata_pairwise_disjoint R n mu U0 S0 U
    S' G' alpha beta d hStrat (val i) (val i') (-a+x) hx'.1 hy'.1).
have hM i : @is_functional_analytic_submanifold R n m W' (M i) /\
    @open XT (P i) /\ M i `<=` P i /\ (spt T `&` P i) `<=` M i /\
    sptB T `<=` W `\` M i /\
    (@closure XT (M i) `&` (ball a s `\` N0)) `<=` M i.
  have hi : dim (val i) = m := elimT eqP (valP i).
  have [hFunc [hOpen [hSub [eR hApart]]]] := hReg (val i) hi.
  split.
  - have [f [g hD]] := (@functional_analytic_presentation_exists R n m
      U (Sreg (val i))).1 hFunc.
    have hD' := @analytic_chain_stratum_translate_presentation R n m U
      (Sreg (val i)) f g (-a) hD.
    exact: (@functional_analytic_presentation_exists R n m W' (M i)).2
      (ex_intro _ _ (ex_intro _ _ hD')).
  split; first exact: analytic_block_translate_open hOpen.
  split.
  - move=> x hx; change (O (val i) (-a+x)).
    have hx' : Sreg (val i) (-a+x) := hx.
    by rewrite eR in hx'; exact hx'.1.
  split.
  - move=> x [hxT hxP].
    have hxO : O (val i) (-a+x) := hxP.
    have [hxU hxNL] := @hSub (-a+x) hxO.
    have [hxS | [l _ hSl]] := hCover x hxT hxU.
    + exfalso; exact: hxNL (@hL0 (-a+x) (conj hxU hxS)).
    have e : l = val i.
      apply: contrapT => hn.
      have h : (O (val i) `&` S' l) (-a+x) := conj hxO hSl.
      by rewrite (hApart l hn) in h.
    by change (Sreg (val i) (-a+x)); rewrite e in hSl; split=> //; split.
  split.
  - move=> x hx; split; first exact hx.1.
    move=> hxM.
    have [hxI [hxU hxNL]] : Sreg (val i) (-a+x) := hxM.
    have hB' : shift a (sptB T) (-a+x).
      by change (sptB T (a+(-a+x))); rewrite hCancel.
    have hxS0 := @hBoundary (-a+x) (conj hB' hxU).
    exact: hxNL (@hL0 (-a+x) (conj hxU hxS0)).
  move=> x [hxC [hxA hxNL]].
  have hxU := hxBall x hxA.
  change (Sreg (val i) (-a+x)).
  have hSinc : Sreg (val i) `<=` S' (val i) by move=> y [].
  have hxRelative : @closure XT (Sreg (val i)) (-a+x).
    have hEq := @analytic_chain_stratum_translate_closure R n
      (Sreg (val i)) (-a).
    have h : shift (-a) (@closure XT (Sreg (val i))) x by rewrite hEq.
    exact h.
  have hxCl : @closure XT (S' (val i)) (-a+x).
    exact: (@closureS XT _ _ hSinc _ hxRelative).
  have [hxS | hxG] := analytic_stratification_boundary hStrat
    (conj hxU hxCl).
  - by split=> //; split.
  exfalso; apply: hxNL; exact: (@hLG (val i) (-a+x) hxG).
exists s; split=> //; split=> //.
apply: (@analytic_chain_local_stratum_assembly R h2 n j W hW
  W' N0 a s T J M P hmn hW' hs (@analytic_chain_norm_ball_open a s)
  hK hNullN hMSpt hDisj hM hTIF).
Qed.
End AnalyticLocalDecomposition.
