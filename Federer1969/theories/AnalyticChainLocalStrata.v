(** Federer (1969), 4.2.28, p. 434. Apply the corrected
    uniform-ball stratification to the actual analytic hulls
    of the current's support and boundary support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  NormBoundedLinearTopology HilbertFormCompactness AlternatingForms
  FiniteCoordinates FiniteDualDimension SetGermUP SetGermSealed
  SetGermLaws SetGermOrder SetGermBooleanOrder SetGermBoundary
  AnalyticVarietyGermUP AnalyticVarietyGermBooleanClosure
  AnalyticGermRing GermVanishingSealed IdealVarietyGermSealed
  AnalyticDepthSealed AnalyticSetLocalDepth AnalyticHullMinimality
  FiniteNormCommonClosedBall AnalyticFiniteStratificationUP
  Federer349UniformBalls
  FiniteAnalyticVarietyUP
  CurrentSpaces CurrentBoundary FunctionalSupportRelativeClosed
  HausdorffMeasure MeasureAlmostBasic AnalyticChainUP
  AnalyticChainBlockTranslation AnalyticChainLocalSupportHull
  AnalyticChainStratumGermNull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainLocalStrata.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation NT := (real_norm_metric_space hNX).
Local Notation XT := (Topological.clone NT _).
Local Notation IT := (inner_metric_space hB).
Local Notation Gm := (@set_germ_space XT 0).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation ideal := (@AnalyticSetIdeal.value R X NX hNX 0).
Local Notation depth := (@AnalyticDepth.value R X ip hB n e he (dual_basis he)).
Local Notation dimG x := (depth (ideal x)).
Local Notation hull hI := (@IdealVarietyGerm.value R X NX hNX 0 _ hI).
Local Notation germ := (@set_germ XT 0).
Local Notation meet := (@SetGerms.meet XT 0).
Local Notation join := (@SetGerms.join XT 0).
Local Notation neg := (@SetGerms.neg XT 0).
Local Notation shift := (@analytic_block_translate_set R n).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation ball r := ([set x : X | NX x < r]).
Local Notation closedBall r := ([set x : X | NX x <= r]).
Local Notation Strat := (@is_analytic_finite_stratification R n).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Variable T : @current_space R h2 n W hW m.
Local Notation supp := (@current_support R h2 n W hW m T).
Local Notation suppB := (@current_support R h2 n W hW j
  (@current_boundary R h2 n j W hW T)).

(** Source for [analytic_chain_local_strata_at_support]: the
    choice of common balls in Federer 4.2.28, p. 434 retains
    the two original supports and eliminates the Hausdorff
    mass of every lower-dimensional exceptional variety. *)
Theorem analytic_chain_local_strata_at_support a :
  @is_analytic_chain R h2 n W hW m T -> supp a ->
  exists (alpha beta : Gm) (d : nat) (U0 S0 : set X) (mu : nat)
    (V S G : 'I_mu -> set X) (rho : R),
    (d <= m)%N /\ 0 < rho /\
      @is_finite_analytic_variety R X NX hNX U0 S0 /\
      @is_analytic_finite_stratification R n alpha beta d U0 S0 mu V S G /\
    forall r, 0 < r -> r < rho ->
      closedBall r `<=` (shift a W `&` U0) /\
      (shift a supp `&` ball r `<=` S0 `|` (\bigcup_i S i)) /\
      shift a suppB `&` ball r `<=` S0 /\
      H (S0 `&` ball r) = 0%E /\ (forall i, H (G i `&` ball r) = 0%E) /\
      @is_analytic_finite_stratification R n alpha beta d U0 S0 mu
        (fun _ => ball r)
        (fun i => ball r `&` S i) (fun i => ball r `&` G i).
Proof.
move=> [_ hDim hDimB] ha.
have [hI [hVar hSub hDA]] := @analytic_chain_local_support_hull R n supp a.
have [hJ [hVarB hSubB hDB]] := @analytic_chain_local_support_hull R n suppB a.
pose alpha := hull hI.
pose beta := hull hJ.
pose d := dimG alpha.
have hd : (d <= m)%N by rewrite /d hDA; exact: hDim a ha.
have hNE : alpha <> germ set0.
  move=> eA.
  apply: (@analytic_set_translated_nonempty R n supp a ha).
  apply: set_germ_subset_empty.
  by rewrite -eA.
have hOpenW : @open XT W.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
have hWa : W a := ha.1.
have hBetaDepth : beta = germ set0 \/ (dimG beta <= j)%N.
  case: (pselect (suppB a)) => [haB | haB].
  - right; by rewrite /beta hDB; exact: hDimB a haB.
  left.
  have hClosed := @functional_support_relative_closed R X (A_m X R^o j)
    NX hNX W (@current_test_space R h2 n W hW j)
    (@current_test_value R h2 n W hW j)
    (@current_value R h2 n W hW j (@current_boundary R h2 n j W hW T)).
  have eB := @analytic_chain_local_closed_support_empty_germ R n W suppB a
    hOpenW hWa haB hClosed.
  apply: set_germ_subset_empty.
  apply: (@analytic_hull_minimality R X NX hNX 0 (germ (shift a suppB))
    (germ set0) hJ).
  - exact: (@analytic_variety_germ_empty R X NX hNX 0).
  by rewrite eB; exact: set_germ_empty_subset.
have [U0 [S0 [hU00 [hVar0 eBeta]]]] := hVarB.
have eBeta' : germ S0 = beta := eBeta.
have [mu [V [S [G [rho [hRho [hStrat hBalls]]]]]]] :=
  @federer_3_4_9_uniform_balls R n alpha beta d U0 S0
    hVar hNE (erefl d) hU00 hVar0 eBeta.
have hAlphaCover : set_germ_subset alpha (join beta (meet alpha (neg beta))).
  have [S1 eAlpha] := @set_germ_has_representative XT 0 alpha.
  rewrite -eAlpha -eBeta' (@set_germ_complement_equation XT 0 _ _ _
    (@SetGerms.laws XT 0)).
  rewrite (@set_germ_intersection_equation XT 0 _ _ _ (@SetGerms.laws XT 0)).
  rewrite (@set_germ_union_equation XT 0 _ _ _ (@SetGerms.laws XT 0)).
  apply: set_germ_subset_from_sets => x hx.
  case: (pselect (S0 x)); by [left | right; split].
have hSub' : set_germ_subset (germ (shift a supp)) alpha := hSub.
have hSCover := set_germ_subset_transitive hSub' hAlphaCover.
rewrite (analytic_stratification_germ hStrat) -eBeta' in hSCover.
rewrite (@set_germ_union_equation XT 0 _ _ _ (@SetGerms.laws XT 0)) in hSCover.
have [N1 [hN1 [hN10 hTN]]] :=
  (@set_germ_subset_original XT 0 (shift a supp) (S0 `|` (\bigcup_i S i))).1
    hSCover.
have hSBeta : set_germ_subset (germ (shift a suppB)) (germ S0)
  by rewrite eBeta.
have [N2 [hN2 [hN20 hBN]]] :=
  (@set_germ_subset_original XT 0 (shift a suppB) S0).1 hSBeta.
have hD0 : germ S0 = germ set0 \/ (dimG (germ S0) <= j)%N
  by rewrite eBeta'.
have hS0Var : @is_analytic_variety_germ R X NX hNX 0 (germ S0)
  by exists U0, S0; split=> //; split.
have [N0 [hN0 [hN00 hMass0]]] :=
  @analytic_chain_stratum_germ_higher_null R n S0 j hS0Var hD0.
have hGNull i : exists O : set X, @open XT O /\ O 0 /\ H (G i `&` O) = 0%E.
  have hVG := analytic_stratification_boundary_analytic hStrat i.
  have hV0 := (analytic_stratification_neighbourhoods hStrat i).2.1.
  have hGVar : @is_analytic_variety_germ R X NX hNX 0 (germ (G i))
    by exists (V i), (G i); split=> //; split.
  apply: (@analytic_chain_stratum_germ_higher_null R n (G i) j hGVar).
  case: (analytic_stratification_boundary_dimension hStrat i) => hGi.
  - by left.
  right; rewrite -ltnS; exact: leq_trans hGi hd.
have [O hO] := choice hGNull.
pose N := (shift a W `&` U0) `&` (N1 `&` (N2 `&` N0)).
have hN : @open XT N.
  exact: openI (openI (@analytic_block_translate_open R n a W hOpenW) hVar0.1)
    (openI hN1 (openI hN2 hN0)).
have hShift0 : shift a W 0 by change (W (a+0)); rewrite addr0.
have hN0' : N 0 := conj (conj hShift0 hU00) (conj hN10 (conj hN20 hN00)).
have [rho' [hRho' hCommon]] := @finite_norm_common_closed_ball R X NX hNX
  (Finite.clone 'I_mu _) N O hN hN0' (fun i => conj (hO i).1 (hO i).2.1).
pose r0 := Num.min rho rho'.
exists alpha, beta, d, U0, S0, mu, V, S, G, r0.
split; first exact hd.
split; first by rewrite /r0 lt_min hRho hRho'.
split; first exact hVar0.
split; first exact hStrat.
move=> r hr; rewrite /r0 lt_min=> /andP [hr1 hr2].
have hSmall x : ball r x -> N x /\ forall i, O i x.
  move=> hx; exact: hCommon r hr hr2 x (ltW hx).
split.
- move=> x hx; exact: (hCommon r hr hr2 x hx).1.1.
split.
- move=> x [hx hxR]; exact: hTN x hx (hSmall x hxR).1.2.1.
split.
- move=> x [hx hxR]; exact: hBN x hx (hSmall x hxR).1.2.2.1.
split.
- apply: (@measure_null_subset R IT H (@hausdorff_measure_is_measure R IT m)
    _ _ _ hMass0).
  by move=> x [hx hxR]; split; [exact hx | exact: (hSmall x hxR).1.2.2.2].
split; last exact: hBalls r hr hr1.
move=> i.
apply: (@measure_null_subset R IT H (@hausdorff_measure_is_measure R IT m)
  _ _ _ (hO i).2.2).
by move=> x [hx hxR]; split; [exact hx | exact: (hSmall x hxR).2 i].
Qed.
End AnalyticChainLocalStrata.
