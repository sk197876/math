(** Federer (1969), 4.2.28, p. 434. Finitely many local
    representatives in a group closed under the original
    measurable cuts give a global representative in that
    group, when their open sets cover the support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms CurrentDomain
  CurrentSpaces CurrentSupportExtensionality CurrentSupportLinearUnion
  CurrentSupportNegate
  CurrentIntegrationCriterion CurrentMeasurableRestriction
  FunctionalSupportRelativeClosed NormalisedCurrentSealed MeasureUP
  TopologicalGroupUP AnalyticChainCutLocalSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticFinitePasting.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation UT := (current_domain R n W).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation Rep := (@is_integration_representable_current R h2 n m W hW).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m W hW T hT).
Variable T : CT.
Variable H : set CT.
Hypothesis hGroup : is_subgroup (fun S Q : CT => S+Q) (fun S => -S) 0 H.
Hypothesis hRep : forall Q, H Q -> Rep Q.
Variable I : finType.
Variable A : I -> set X.
Hypothesis hA : forall i, @open XT (A i).
Local Notation PA i := (@set_val X W @^-1` (A i)).
Hypothesis hMeas : forall i Q (hQ : Rep Q), measure_measurable (mu Q hQ) (PA i).
Hypothesis hCut : forall i Q (hQ : H Q),
  H (@current_measurable_restriction R h2 n m W hW Q (@hRep Q hQ)
    (PA i) (@hMeas i Q (@hRep Q hQ))).

(** Source for [analytic_chain_finite_pasting]: the compact
    generation assertion in Federer 4.2.28, p. 434 follows
    by adding the current difference restricted to each
    original open ball in a finite support cover. *)
Theorem analytic_chain_finite_pasting (P : I -> CT) :
  (forall i, H (P i)) ->
  (forall i, spt (T - P i) `<=` W `\` A i) ->
  spt T `<=` (\bigcup_i A i) ->
  H T.
Proof.
move=> hP hAgrees hCover.
have hLin c (S Q : CT) x : spt (c*:S+Q) x -> spt S x \/ spt Q x.
  exact: (@current_support_linear_union R h2 n m W hW c S Q x).
have hAdd (S Q : CT) x : spt (S+Q) x -> spt S x \/ spt Q x.
  have h := hLin 1 S Q x; by rewrite scale1r in h.
have hSub (S Q : CT) x : spt (S-Q) x -> spt S x \/ spt Q x.
  have h := hLin (-1) Q S x; rewrite scaleN1r addrC in h.
  by move=> hx; case: (h hx); [right | left].
have hSubNeg (S Q : CT) x : spt (S-Q) x -> spt (Q-S) x.
  by rewrite -opprB current_support_negate.
have hWOpen : @open XT W.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
have [F [hF eF]] := @functional_support_relative_closed R X (A_m X R^o m)
  NX hNX W (@current_test_space R h2 n W hW m)
  (@current_test_value R h2 n W hW m) (@current_value R h2 n W hW m T).
have eSupp : spt T = W `&` F := eF.
have hBuild (l : seq I) : exists Q : CT, H Q /\ spt Q `<=` spt T /\
    forall i, i \in l -> spt (T-Q) `<=` W `\` A i.
  elim: l=> [|i l [Q [hQ [hQS hQAgrees]]]].
  - exists 0; split; first exact: subgroup_unit hGroup.
    split.
    + move=> x hx; exfalso.
      exact: ((@current_empty_support_iff_zero R h2 n m W hW (0:CT)).2
        (erefl 0) x hx).
    by move=> j; rewrite in_nil.
  pose D := P i - Q.
  have hD : H D := subgroup_mul hGroup (hP i) (subgroup_inv hGroup hQ).
  pose hDA := @hMeas i D (@hRep D hD).
  pose J := @current_measurable_restriction R h2 n m W hW D
    (@hRep D hD) (PA i) hDA.
  have hJ : H J := @hCut i D hD.
  have hDCarrier x : A i x -> spt D x -> spt T x.
    move=> hxA hxD.
    have [hxP | hxQ] := hSub (P i) Q x hxD; last exact: (@hQS x hxQ).
    have e : P i = (P i - T) + T by rewrite subrK.
    rewrite {1}e in hxP.
    have [hxDiff | hxT] := hAdd (P i - T) T x hxP; last exact hxT.
    exfalso; exact: (@hAgrees i x (hSubNeg (P i) T x hxDiff)).2 hxA.
  have hJCarrier : spt J `<=` spt T.
    move=> x hx; rewrite eSupp; split; first exact hx.1.
    apply: contrapT=> hNot.
    pose O := W `&` ~` F.
    have hO : @open XT O := openI hWOpen (closed_openC hF).
    have hNo (z : UT) : PA i z -> O (set_val z) -> ~ spt D (set_val z).
      move=> hzA [hzW hzF] hzD; apply: hzF.
      have h := hDCarrier (set_val z) hzA hzD.
      by rewrite eSupp in h; exact h.2.
    have hFar := @analytic_chain_cut_local_support R h2 n m W hW D
      (@hRep D hD) (PA i) hDA O hO hNo.
    exact: (@hFar x hx).2 (conj hx.1 hNot).
  exists (Q+J); split.
  - exact: (@subgroup_mul CT _ _ _ H hGroup Q J hQ hJ).
  split.
  - move=> x hx; have [hxQ | hxJ] := hAdd Q J x hx.
    + exact: (@hQS x hxQ).
    exact: (@hJCarrier x hxJ).
  move=> k; rewrite in_cons=> /orP [/eqP -> | hk].
  - have hGone := @analytic_chain_cut_interior_agreement R h2 n m W hW D
      (@hRep D hD) (PA i) hDA (A i) (@hA i) (fun _ hx => hx).
    have e : T - (Q+J) = (T-P i) + (D-J).
      by rewrite /D opprD !addrA subrK.
    rewrite e=> x hx; split; first exact hx.1.
    move=> hxAi.
    have [hxDiff | hxC] := hAdd (T-P i) (D-J) x hx.
    + exact: (@hAgrees i x hxDiff).2 hxAi.
    exact: (@hGone x hxC).2 hxAi.
  have hOld := hQAgrees k hk.
  have hNo (z : UT) : PA i z -> A k (set_val z) -> ~ spt D (set_val z).
    move=> hzI hzK hzD.
    have e : D = (P i - T) + (T-Q) by rewrite /D addrA subrK.
    rewrite e in hzD.
    have [hzDiff | hzOld] := hAdd (P i - T) (T-Q) (set_val z) hzD.
    + exact: (@hAgrees i _ (hSubNeg (P i) T (set_val z) hzDiff)).2 hzI.
    exact: (@hOld _ hzOld).2 hzK.
  have hFar := @analytic_chain_cut_local_support R h2 n m W hW D
    (@hRep D hD) (PA i) hDA (A k) (@hA k) hNo.
  rewrite opprD addrA=> x hx; split; first exact hx.1.
  move=> hxA; have [hxOld | hxJ] := hSub (T-Q) J x hx.
  - exact: (@hOld x hxOld).2 hxA.
  exact: (@hFar x hxJ).2 hxA.
have [Q [hQ [hQS hQA]]] := hBuild (enum I).
have hZero : T-Q = 0.
  apply: (@current_empty_support_iff_zero R h2 n m W hW (T-Q)).1.
  move=> x hx.
  have hxT : spt T x.
    have [hxT | hxQ] := hSub T Q x hx; first exact hxT.
    exact: (@hQS x hxQ).
  have [i _ hi] := @hCover x hxT.
  have hMem : i \in enum I by rewrite mem_enum.
  exact: (@hQA i hMem x hx).2 hi.
have eT : T = Q := subr0_eq hZero.
by rewrite eT.
Qed.
End AnalyticFinitePasting.
