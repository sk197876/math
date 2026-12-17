(** Federer (1969), 4.2.28, pp. 433–434. The analytic cut
    by an open ball gives a compact integral representative
    on that ball. The support comparisons are used in
    4.3.18–19, pp. 459–460. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  MetricClosedBalls EuclideanNormClosedBalls SmoothCompactSet RealMetricBackground
  CurrentDomain CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole
  NormalisedCurrentSealed MeasureUP CurrentSlicesUP IntegralCurrentClassesUP
  LocallyRectifiableCurrentRepresentation AnalyticChainUP AnalyticChainLocalBlockGroup
  AnalyticChainLocalPositiveCut AnalyticChainCutLocalSupport AnalyticChainCompactGeneration
  AnalyticChainLocalBallBlocks AnalyticChainSphereCutRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainCompactBallGerm.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation UT := (current_domain R n Full).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Ana := (@is_analytic_chain R h2 n Full hFull m).
Local Notation Int := (@is_integral_current R h2 n Full hFull m).
Local Notation Ball a r := [set x : XT | mdist a x < r].
Local Notation BallDomain a r := (@set_val X Full @^-1` (Ball a r)).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full hFull).
Local Notation Mu T hT := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation Cut T hT A hA := (@current_measurable_restriction R h2 n m Full hFull T hT A hA).

(** Source for [analytic_chain_compact_ball_cut]: analytic positive
    restriction and compact integrality in Federer 4.2.28,
    pp. 433–434. Retaining the actual cut provides its oriented
    field on the ball for the slice calculation of 4.3.18, p. 459. *)
Theorem analytic_chain_compact_ball_cut (T : C) (a : XT) (r : R) (hT : Ana T) :
  0 < r -> exists (hRep : Rep T) (hBall : measure_measurable (Mu T hRep) (BallDomain a r)),
    let Q := Cut T hRep (BallDomain a r) hBall in
    Ana Q /\ Int Q /\ @compact XT (spt Q) /\
    spt Q `<=` spt T /\ spt (T-Q) `<=` (spt T `\` Ball a r).
Proof.
move=> hr.
pose O := Ball a r.
pose K := @metric_closed_ball R [the metricType R of XT] a r.
pose u := @analytic_chain_sphere_cut R n a r.
have hU := @analytic_chain_sphere_cut_analytic R n a r Full hFull.
have hCont := @analytic_chain_sphere_cut_continuous R n a r.
pose hRep := @locally_rectifiable_current_representable R h2 n m Full hFull T
  (@federer_4_2_28_locally_rectifiable R h2 n Full hFull m T hT).
pose A := @current_slice_strict_superlevel R n Full u 0.
pose hA := @current_slice_strict_superlevel_measurable R h2 n Full hFull u hCont m T hRep 0.
pose Q := @current_measurable_restriction R h2 n m Full hFull T hRep A hA.
have hAnaQ := @analytic_chain_local_positive_cut R h2 n m Full hFull u hCont hU T hRep hT.
have hO : open O := @metric_open_ball_open R XT a r.
have hK : closed K := @metric_closed_ball_closed R XT a r.
have eO (x : UT) : A x <-> O (set_val x).
  change (0 < u (set_val x) <-> is_true (mdist a (set_val x : XT) < r)).
  rewrite metric_sym real_norm_metric_distanceE.
  exact: (@analytic_chain_sphere_cut_positive R n a r hr (set_val x)).
have hOut x : A x -> (~` K) (set_val x) -> ~ spt T (set_val x).
  move=> hX hBad _; apply: hBad.
  exact: ltW ((eO x).1 hX).
have hKQ := @analytic_chain_cut_local_support R h2 n m Full hFull T hRep A hA (~` K)
  (closed_openC hK) hOut.
have hQK : spt Q `<=` K.
  by move=> x hx; apply: contrapT=> hX; exact: (hKQ x hx).2 hX.
pose J := @Build_smooth_compact_set R X N hN Full K (fun _ _ => Logic.I)
  (@euclidean_norm_closed_ball_compact R n a r).
have hCQ := @current_support_compact_bound R h2 n m Full hFull J Q hQK.
have hIQ := @federer_4_2_28_compact_integral R h2 n Full hFull m Q hAnaQ hCQ.
have hQT := @current_measurable_restriction_support_subset R h2 n m Full hFull T hRep A hA.
have hOffO := @analytic_chain_cut_interior_agreement R h2 n m Full hFull T hRep A hA O hO
  (fun x => (eO x).2).
have hOffT : spt (T-Q) `<=` spt T.
  have h := @current_support_linear_union R h2 n m Full hFull (-1) Q T.
  rewrite scaleN1r addrC in h.
  by move=> x hx; case: (h x hx)=> //; exact: hQT.
have eA : A = BallDomain a r.
  by apply/seteqP; split=> x; [exact: (eO x).1|exact: (eO x).2].
have hBall : measure_measurable (Mu T hRep) (BallDomain a r) by rewrite -eA.
have eQ := @current_measurable_restriction_set_congruence R h2 n m Full hFull T hRep
  A (BallDomain a r) hA hBall eA.
exists hRep, hBall; rewrite -eQ -/Q.
split=> //; split=> //; split=> //; split=> // x hx.
exact: conj (hOffT x hx) (hOffO x hx).2.
Qed.

(** Source for [analytic_chain_compact_ball_germ]: the compact
    analytic chain obtained by a ball cut in Federer 4.3.19, p. 460. *)
Theorem analytic_chain_compact_ball_germ (T : C) (a : XT) (r : R) :
  Ana T -> 0 < r ->
  exists Q : C, Ana Q /\ Int Q /\ @compact XT (spt Q) /\
    spt Q `<=` spt T /\ spt (T-Q) `<=` (spt T `\` Ball a r).
Proof.
move=> hT hr.
have [hRep [hBall hQ]] := @analytic_chain_compact_ball_cut T a r hT hr.
by exists (Cut T hRep (BallDomain a r) hBall).
Qed.
End AnalyticChainCompactBallGerm.
