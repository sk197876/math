(** Federer (1969), 4.3.19, p. 460. A ball whose closure
    lies in the analytic domain gives an integral analytic
    restriction. The defining scalar is the squared-radius
    polynomial, as in the positive cut of 4.2.28, p. 433. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  MetricClosedBalls MetricOpenShrinking RealMetricBackground EuclideanNormClosedBalls SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP IntegralCurrentClassesUP
  AnalyticChainUP AnalyticChainGroup AnalyticChainCompactGeneration AnalyticChainLocalBallBlocks
  AnalyticChainSphereCutRegularity
  AnalyticChainCutLocalSupport AnalyticChainLocalPositiveCut.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBallCutOnOpen.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation UT := (current_domain R n U).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation Ana := (@is_analytic_chain R h2 n U hU m).
Local Notation Int := (@is_integral_current R h2 n U hU m).
Variable P : C.
Hypothesis hP : @is_integration_representable_current R h2 n m U hU P.
Variable a : XT.
Variable r : R.
Local Notation O := [set x : XT | mdist a x < r].
Local Notation K := (@metric_closed_ball R [the metricType R of XT] a r).
Local Notation u := (@analytic_chain_sphere_cut R n a r).
Local Notation hCont := (@analytic_chain_sphere_cut_continuous R n a r).
Local Notation A := (@current_slice_strict_superlevel R n U u 0).
Local Notation hA := (@current_slice_strict_superlevel_measurable R h2 n U hU u hCont m P hP 0).
Local Notation Q := (@current_measurable_restriction R h2 n m U hU P hP A hA).

(** Source for [analytic_chain_ball_cut_on_open]: the compact
    ball restriction in Federer 4.3.19, p. 460, with boundary
    analyticity supplied by the ball cutoff in 4.2.28, p. 433. *)
Theorem analytic_chain_ball_cut_on_open : Ana P -> 0 < r -> K `<=` U ->
  Ana Q /\ Int Q /\ spt Q `<=` spt P /\ spt (P-Q) `<=` U `\` O.
Proof.
move=> hAnaP hr hKU.
have hUana := @analytic_chain_sphere_cut_analytic R n a r U hU.
have hAnaQ := @analytic_chain_local_positive_cut R h2 n m U hU u hCont hUana P hP hAnaP.
have hO := @metric_open_ball_open R XT a r.
have hK := @metric_closed_ball_closed R XT a r.
have eO (x : UT) : A x <-> O (set_val x).
  change (0 < u (set_val x) <-> is_true (mdist a (set_val x : XT) < r)).
  rewrite metric_sym real_norm_metric_distanceE.
  exact: (@analytic_chain_sphere_cut_positive R n a r hr (set_val x)).
have hOut x : A x -> (~` K) (set_val x) -> ~ spt P (set_val x).
  move=> hX hBad _; apply: hBad.
  exact: ltW ((eO x).1 hX).
have hKQ := @analytic_chain_cut_local_support R h2 n m U hU P hP A hA (~` K)
  (closed_openC hK) hOut.
have hQK : spt Q `<=` K.
  by move=> x hx; apply: contrapT=> hX; exact: (hKQ x hx).2 hX.
pose J := @Build_smooth_compact_set R X N hN U K hKU (@euclidean_norm_closed_ball_compact R n a r).
have hCQ := @current_support_compact_bound R h2 n m U hU J Q hQK.
have hQInt := @federer_4_2_28_compact_integral R h2 n U hU m Q hAnaQ hCQ.
split=> //; split=> //; split.
  exact: (@current_measurable_restriction_support_subset R h2 n m U hU P hP A hA).
exact: (@analytic_chain_cut_interior_agreement R h2 n m U hU P hP A hA O hO (fun x => (eO x).2)).
Qed.
End AnalyticChainBallCutOnOpen.
