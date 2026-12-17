(** Federer (1969), 4.3.18, p. 459. The trace of the boundary
    at time zero is invariant under the simultaneous time and space
    dilation. Its negative spatial image is an analytic oriented cone. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws RealMetricBackground TopologicalBorel
  CurrentSpaces CurrentDomain CurrentSupportGeometry CurrentBoundary CurrentBoundarySupport
  CurrentProperSupport CurrentProperSupportDomain CurrentPushforwardSealed
  CurrentPushforwardBoundary CurrentPushforwardDataIndependence CurrentSlicesUP
  CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole CurrentRectifiableSourceUP
  AnalyticChainUP AnalyticChainLocalBlockGroup LocallyRectifiableCurrentRepresentation
  EuclideanBlockLinearMaps CurrentEuclideanLinearSmooth
  CurrentOrientedCone AnalyticCurrentTangentReduction
  CurrentInvariantBorelCut AnalyticChainZeroLevelRestriction AnalyticChainBoundaryTrace
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupAnalytic AnalyticBlowupTimeRegularity
  AnalyticCurrentBlowupAction AnalyticCurrentBlowupInvariant AnalyticBlowupTraceProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupBoundaryCone.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation Spt i j := (@current_support R h2 i (Full i) (hFull i) j).
Local Notation Ana i j := (@is_analytic_chain R h2 i (Full i) (hFull i) j).
Local Notation bd := (@current_boundary R h2 d m (Full d) (hFull d)).
Local Notation UT := (current_domain R d (Full d)).
Local Notation p := (@analytic_blowup_time R n).
Local Notation hp := (@analytic_blowup_time_continuous R n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation a := (@analytic_blowup_action R n).
Local Notation hA r := (@analytic_blowup_action_class R n r).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation Z := (@current_slice_level R d (Full d) p 0).
Local Notation Action j r hr P := (@analytic_blowup_action_image R h2 n j r hr P).
Local Notation AP j r hr P := (@analytic_blowup_action_proper R h2 n j r hr P).

Variable S : C d m.+1.
Hypothesis hS : Ana d m.+1 S.
Hypothesis hSPos : forall w, Spt d m.+1 S w -> 0 <= p w.
Hypothesis hInv : forall r (hr : 0 < r), Action m.+1 r hr S = S.
Local Notation B := (bd S).

(** Source for [analytic_blowup_boundary_representable]: the
    variation of the boundary in the estimate of Federer 4.3.18,
    p. 459, exists by 4.2.28, p. 434. *)
Lemma analytic_blowup_boundary_representable :
  @is_integration_representable_current R h2 d m (Full d) (hFull d) B.
Proof.
apply: locally_rectifiable_current_representable.
apply: federer_4_2_28_locally_rectifiable.
exact: federer_4_2_28_boundary.
Qed.
Local Notation hB := analytic_blowup_boundary_representable.
Local Notation hZ := (@current_slice_level_measurable R h2 d (Full d) (hFull d) p hp m B hB 0).
Local Notation Pos := (@current_slice_strict_superlevel R d (Full d) p 0).
Local Notation hPos := (@current_slice_strict_superlevel_measurable R h2 d (Full d) (hFull d) p hp m B hB 0).

(** Source for [analytic_blowup_zero_boundary_trace]: the
    current (∂S) restricted to ker p in Federer 4.3.18, p. 459. *)
Definition analytic_blowup_zero_boundary_trace : C d m :=
  @current_measurable_restriction R h2 d m (Full d) (hFull d) B hB Z hZ.
Local Notation P := analytic_blowup_zero_boundary_trace.

Lemma analytic_blowup_zero_boundary_trace_conditions :
  Ana d m P /\ Spt d m P `<=` [set w | p w = 0].
Proof.
have hSupport w : Spt d m B w -> 0 <= p w.
  move=> hw; exact (@hSPos w (@current_boundary_support_subset R h2 d m (Full d) (hFull d) S w hw)).
have eP : B - @current_measurable_restriction R h2 d m (Full d) (hFull d)
  B hB Pos hPos = P :=
  @analytic_chain_zero_level_restriction R h2 d m (Full d) (hFull d) p hp B hB hSupport.
rewrite -eP.
exact: (@analytic_chain_boundary_trace R h2 d m (Full d) (hFull d) p hp
  (@analytic_blowup_time_analytic R n) S hB hS hSPos).
Qed.

Local Lemma blowup_boundary_trace_invariant r (hr : 0 < r) : Action m r hr P = P.
Proof.
pose F := @current_map_on_domain R d d (Full d) (Full d) (a r) Range.
have hZB : borel_set Z.
  apply: closed_borel_set.
  change (closed ((fun w : UT => p (set_val w)) @^-1` [set (0 : R)])).
  apply: ((@continuous_closedP UT (real_line_metric R) _).1
    (@current_slice_composed_continuous R d (Full d) p hp)).
  exact: accessible_closed_set1 (hausdorff_accessible (@metric_hausdorff R (real_line_metric R))) _.
have eZ : F @^-1` Z = Z.
  apply/seteqP; split=> w.
  - exact: ((@analytic_blowup_action_zero_time R n r (set_val w) hr).1).
  - exact: ((@analytic_blowup_action_zero_time R n r (set_val w) hr).2).
have hBd := @current_pushforward_boundary R h2 d d m (Full d) (Full d) (hFull d) (hFull d)
  S (a r) Range (hA r) (AP m.+1 r hr S).
have eBd : Action m r hr B = B.
  have eL : bd (Action m.+1 r hr S) = B by rewrite (@hInv r hr).
  have eR : _ = Action m r hr B := @current_pushforward_data_independent R h2 d d m
    (Full d) (Full d) (hFull d) (hFull d) B (a r) Range Range (hA r) (hA r)
    (@current_pushforward_boundary_proper R h2 d d m (Full d) (Full d) (hFull d)
      S (a r) Range (AP m.+1 r hr S)) (AP m r hr B).
  exact: (eq_trans (esym eR) (eq_trans (esym hBd) eL)).
have hCut := @current_invariant_borel_cut R h2 d m (Full d) (hFull d) (a r) Range (hA r)
  (fun P => AP m r hr P) B hB Z hZB eZ eBd.
pose hZ' := @current_slice_borel_set_measurable R h2 d (Full d) (hFull d) m B hB Z hZB.
pose Q := @current_measurable_restriction R h2 d m (Full d) (hFull d) B hB Z hZ'.
change (Action m r hr Q = Q) in hCut.
rewrite /Q in hCut.
by rewrite (Prop_irrelevance hZ' hZ) in hCut.
Qed.

(** Source for [analytic_blowup_boundary_cone]: the actual
    current C = -q#[(∂S)⌞ker p] in Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_boundary_cone :
  exists hProper : @is_current_proper_on_support R h2 d n m (Full d) (hFull d) (Full n) P q Range,
    let Q := @CurrentPushforward.value R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
      P q Range hq hProper in
    Ana n m (-Q) /\ @is_oriented_current_cone R h2 n m (-Q).
Proof.
have [hPA hPS] := analytic_blowup_zero_boundary_trace_conditions.
pose hProper := @analytic_blowup_trace_projection_proper R h2 n m P hPS.
exists hProper.
pose Q := @CurrentPushforward.value R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
  P q Range hq hProper.
change (Ana n m (-Q) /\ @is_oriented_current_cone R h2 n m (-Q)).
have hQa := @analytic_blowup_trace_projection_analytic R h2 n m P hPA hPS.
have hCone := @analytic_blowup_trace_projection_cone R h2 n m P hPS blowup_boundary_trace_invariant.
split; first exact: analytic_chain_negate hQa.
exact: (@analytic_cone_negate R h2 n m Q hCone).
Qed.
End AnalyticBlowupBoundaryCone.
