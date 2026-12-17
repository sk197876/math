(** Federer (1969), 4.2.28, pp. 433–434. The analytic
    positive cut of the local block sum gives the cut of
    a general analytic chain, as used in 4.3.18, p. 459. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormAnalyticUP RealMetricBackground MetricClosedBalls
  CurrentDomain CurrentSpaces CurrentSupportGeometry CurrentSupportExtensionality
  CurrentIntegrationCriterion CurrentMeasurableRestriction NormalisedCurrentSealed
  MeasureUP CurrentSlicesUP FlatChainLocalisationOpen
  TopologicalGroupUP GeneratedAdditiveSubgroupSealed GeneratedAdditiveSubgroupUP
  AnalyticChainUP AnalyticChainGroup AnalyticChainLocalBlockGroup
  AnalyticChainCompactBlockUP AnalyticChainCompactBlockGroup
  AnalyticChainCompactBlockCutGroup AnalyticChainCutLocalSupport
  AnalyticChainSuperlevelCutLinear LocallyRectifiableCurrentRepresentation
  AnalyticChainGermTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainLocalPositiveCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation Ana := (@is_analytic_chain R h2 n U hU m).
Local Notation Rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation Group := (@analytic_compact_block_group R h2 n U hU m).
Variable u : X -> R.
Hypothesis hCont : continuous (u : XT -> real_line_metric R).
Hypothesis hAna : @norm_analytic R X R^o N (fun z : R^o => `|z|) hN
  (@scalar_absolute_value_norm R) U u.
Local Notation A := (@current_slice_strict_superlevel R n U u 0).
Local Notation hA Q hQ := (@current_slice_strict_superlevel_measurable R h2 n U hU u hCont m Q hQ 0).
Local Notation cut Q hQ := (@current_measurable_restriction R h2 n m U hU Q hQ A (hA Q hQ)).

Local Lemma analytic_chain_local_representable (T : C) : Ana T -> Rep T.
Proof.
move=> hT; apply: (@locally_rectifiable_current_representable R h2 n m U hU T).
exact: (@federer_4_2_28_locally_rectifiable R h2 n U hU m T hT).
Qed.

(** Source for [analytic_chain_local_positive_cut]: the analytic
    restriction of Federer 4.2.28, p. 433, on arbitrary open domains.
    The calculation with local representatives uses the block sum
    on p. 434. No compactness of the entire chain is needed. *)
Theorem analytic_chain_local_positive_cut (T : C) (hT : Rep T) : Ana T -> Ana (cut T hT).
Proof.
move=> hAnaT.
apply: (@analytic_chain_germ_transfer R h2 n U hU m (cut T hT))=> a ha.
have [P [hP hOff]] : exists P : C, Group P /\ ~ spt (T-P) a.
  case: (pselect (spt T a))=> hx.
  - have [r [P [hr [hU' [hP hGerm]]]]] :=
      @analytic_chain_local_block_group R h2 n U hU m T a hAnaT hx.
    exists P; split=> // h.
    apply: (hGerm a h).2.
    change (N (a-a) < r).
    by rewrite subrr (real_seminorm_zero hN.1).
  - exists 0; split; last by rewrite subr0.
    have hGen := @GeneratedAdditiveSubgroup.laws C (@is_analytic_compact_block R h2 n m U hU).
    exact: subgroup_unit (generated_additive_subgroup_subgroup hGen).
have hAnaP := (@analytic_compact_block_group_analytic_rectifiable R h2 n U hU m P hP).1.
pose hRepP := analytic_chain_local_representable hAnaP.
have hPcut := @analytic_chain_compact_group_positive_cut R h2 n U hU u hCont hAna m P hRepP hP.
exists (cut P hRepP); split.
  exact: (@analytic_compact_block_group_analytic_rectifiable R h2 n U hU m _ hPcut).1.
pose D := (-1:R) *: P+T.
have eD : D = T-P by rewrite /D scaleN1r addrC.
have hD : Ana D.
  rewrite /D scaleN1r.
  exact: (@subgroup_mul C _ _ _ Ana (@federer_4_2_28_subgroup R h2 n U hU m) (-P) T
    (@analytic_chain_negate R h2 n U hU m P hAnaP) hAnaT).
pose hRepD := analytic_chain_local_representable hD.
have eCut := @analytic_chain_superlevel_cut_linear R h2 n m U hU u hCont 0
  (-1) P T hRepP hT hRepD (hA P hRepP) (hA T hT) (hA D hRepD).
have eSum : (-1:R) *: cut P hRepP+cut T hT = cut T hT-cut P hRepP.
  by rewrite scaleN1r addrC.
rewrite eSum in eCut.
rewrite -eCut.
have [r [hr hR]] := @flat_chain_localisation_open_ball_complement R h2 n U hU m (T-P) a ha hOff.
pose O := [set x : XT | mdist (a : XT) x < r].
have hO : open O := @metric_open_ball_open R XT a r.
have hAvoid z : A z -> O (set_val z) -> ~ spt D (set_val z).
  move=> _ hZ; rewrite eD.
  apply: hR.
  by move: hZ; rewrite /O /= metric_sym real_norm_metric_distanceE.
have hZ := @analytic_chain_cut_local_support R h2 n m U hU D hRepD A (hA D hRepD) O hO hAvoid.
move=> h; apply: (hZ a h).2.
by rewrite /O /= mdistxx.
Qed.
End AnalyticChainLocalPositiveCut.
