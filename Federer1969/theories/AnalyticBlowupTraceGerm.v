(** Federer (1969), 4.3.18, p. 459. Time-zero boundary traces
    computed from the blowup chain and its compact cut have the
    same spatial germ wherever the cut contains the zero section.
    The support of the proper image is controlled by 4.1.7, p. 359. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps
  CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion CurrentEuclideanLinearSmooth
  CurrentPushforwardSealed CurrentPushforwardLinear CurrentPushforwardSupport
  CurrentPushforwardDataIndependence CurrentProperSupport CurrentProperSupportLinear
  CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP
  CurrentSublevelGermAgreement AnalyticChainLinearSectionImage AnalyticChainZeroLevelRestriction
  AnalyticCurrentBlowupMaps AnalyticBlowupTimeRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTraceGerm.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R i))).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation spt i := (@current_support R h2 i (Full i) (hFull i) m).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation e := (@euclidean_last_injection_map R 1 n).
Local Notation p := (@analytic_blowup_time R n).
Local Notation hp := (@analytic_blowup_time_continuous R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation Proper P := (@is_current_proper_on_support R h2 d n m
  (Full d) (hFull d) (Full n) P q Range).
Local Notation Img P hP := (@CurrentPushforward.value R h2 d n m
  (Full d) (Full n) (hFull d) (hFull n) P q Range hq hP).

Local Lemma blowup_trace_zero_injection w : p w=0 -> (e @` setT) w.
Proof.
move=> hw; exists (q w); first exact: Logic.I.
have eJ x : J 0 x=e x.
  rewrite /analytic_blowup_pair /euclidean_last_injection_map /= /euclidean_last_injection.
  by congr (euclidean_block_join (_, _)); apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
by rewrite -eJ -hw analytic_blowup_pair_eta.
Qed.

(** Source for [analytic_blowup_trace_germ_proper]: the properness
    of q on the time-zero carrier in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_trace_germ_proper (P : C d) :
  (forall w, spt d P w -> p w=0) -> Proper P.
Proof.
move=> hP.
apply: (@analytic_section_projection_proper R h2 n d e q (@euclidean_last_block_injectionK R 1 n) m P).
by move=> w hw; apply: blowup_trace_zero_injection; exact: hP w hw.
Qed.

(** Source for [analytic_blowup_trace_germ_project]: restriction
    of the projected trace to the target region in Federer 4.3.18,
    p. 459. At time zero all preimages of W lie in O. *)
Theorem analytic_blowup_trace_germ_project (P Q : C d) (hP : Proper P) (hQ : Proper Q)
    (O : set (XT d)) (W : set (XT n)) :
  (forall w, spt d P w -> p w=0) -> (forall w, spt d Q w -> p w=0) ->
  spt d (P-Q) `<=` ~` O -> (forall x, W x -> O (J 0 x)) ->
  spt n (Img P hP-Img Q hQ) `<=` ~` W.
Proof.
move=> hSP hSQ hOff hW.
pose S := (-1:R)*:Q+P.
have eS : S = P - Q by rewrite /S scaleN1r addrC.
have hS : Proper S := @current_proper_support_linear R h2 d n m (Full d) (hFull d)
  (Full n) q Range (-1) Q P hQ hP.
have eI := @current_pushforward_linear R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
  q Range hq (-1) Q P hQ hP hS.
change (Img S hS = (-1:R) *: Img Q hQ + Img P hP) in eI.
have eI' : Img S hS = Img P hP - Img Q hQ.
  by rewrite eI scaleN1r addrC.
rewrite -eI'.
move=> y /(@current_pushforward_support_image R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
  S q Range hq hS) [w hw <-] hy.
have hUnion := @current_support_linear_union R h2 d m (Full d) (hFull d) (-1) Q P.
have hT : p w=0 by case: (hUnion w hw); [exact: hSQ w|exact: hSP w].
have hO := hW _ hy.
rewrite -hT analytic_blowup_pair_eta in hO.
by apply: (hOff w _ hO); rewrite -eS.
Qed.

Local Notation Rep := (@is_integration_representable_current R h2 d m (Full d) (hFull d)).
Local Notation Cut T hT A hA := (@current_measurable_restriction R h2 d m (Full d) (hFull d) T hT A hA).
Local Notation A := (@current_slice_closed_sublevel R d (Full d) p 0).
Local Notation B := (@current_slice_strict_superlevel R d (Full d) p 0).
Local Notation Z := (@current_slice_level R d (Full d) p 0).
Local Notation hA T hT := (@current_slice_closed_sublevel_measurable R h2 d (Full d) (hFull d) p hp m T hT 0).
Local Notation hB T hT := (@current_slice_strict_superlevel_measurable R h2 d (Full d) (hFull d) p hp m T hT 0).
Local Notation hZ T hT := (@current_slice_level_measurable R h2 d (Full d) (hFull d) p hp m T hT 0).

Local Lemma blowup_trace_sublevel (T : C d) (hT : Rep T) :
  (forall w, spt d T w -> 0<=p w) -> Cut T hT A (hA T hT) = Cut T hT Z (hZ T hT).
Proof.
move=> hS.
have hAB x : A x <-> ~B x.
  change ((p (set_val x)<=0) <-> ~(0<p (set_val x))).
  by rewrite leNgt; split=> /negP.
have eA := @current_measurable_restriction_complement_pair R h2 d m (Full d) (hFull d)
  T hT A B (hA T hT) (hB T hT) hAB.
have e := congr1 (fun P : C d => P-Cut T hT B (hB T hT)) eA.
rewrite addrK in e.
rewrite -e.
exact: (@analytic_chain_zero_level_restriction R h2 d m (Full d) (hFull d) p hp T hT hS).
Qed.

(** Source for [analytic_blowup_trace_germ]: the time-zero
    restrictions in Federer 4.3.18, p. 459, inherit a boundary
    germ inside the open ball used for the compact cut. *)
Theorem analytic_blowup_trace_germ (T S : C d) (hT : Rep T) (hS : Rep S) (O : set (XT d)) :
  open O -> compact (closure O) -> (forall w, spt d T w -> 0<=p w) ->
  (forall w, spt d S w -> 0<=p w) -> spt d (T-S) `<=` ~` O ->
  spt d (Cut T hT Z (hZ T hT)-Cut S hS Z (hZ S hS)) `<=` ~` O.
Proof.
move=> hO hC hP hQ hOff.
rewrite -(blowup_trace_sublevel hT hP) -(blowup_trace_sublevel hS hQ).
exact: (@current_sublevel_germ_agreement R h2 d m p hp 0 O hO hC T S hT hS hOff).
Qed.
End AnalyticBlowupTraceGerm.
