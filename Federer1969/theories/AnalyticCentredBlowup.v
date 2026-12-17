(** Federer (1969), 4.3.18, pp. 458–459. The tangent cone
    of a positive oriented compact block at zero is the
    negative spatial projection of the time-zero boundary trace.
    Compare that trace and the positive slices after an actual
    compact open-ball cut in the blowup space. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity FiniteIndependence RealMetricBackground MetricClosedBalls CoveringFamilyUP EuclideanBlockLinearMaps
  HausdorffMeasure MeasureUP MeasureBasic CovariantMeasureOpenMeasurability
  CurrentSpaces CurrentDomain CurrentDilation CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry CurrentSupportNegate
  CurrentSlicesUP CurrentProperSupport CurrentPushforwardSealed CurrentEuclideanLinearSmooth
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticManifold AnalyticSubmanifoldUP EuclideanSubmanifoldComponents
  AnalyticChainUP AnalyticChainGroup AnalyticChainOrientationField AnalyticChainOrientationAlgebra
  AnalyticChainBlockCurrentGeometry
  AnalyticChainBlockOrientation AnalyticChainCompactBallGerm AnalyticChainZeroLevelRestriction
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationVariation
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupDifferential
  AnalyticCurrentBlowupPresentation AnalyticCurrentBlowupChain AnalyticCurrentBlowupInvariant
  AnalyticBlowupTimeRegularity AnalyticBlowupBoundaryCone AnalyticBlowupTraceGerm
  AnalyticBlowupTimeLimit AnalyticBlowupCutGeometry AnalyticBlowupSlabPassage AnalyticBlowupPositiveSlice
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentOrientedCone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCentredBlowup.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Hypothesis hm : (0<m)%N.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation Spt i j := (@current_support R h2 i (Full i) (hFull i) j).
Local Notation Ana i j := (@is_analytic_chain R h2 i (Full i) (hFull i) j).
Local Notation Int i j := (@is_integral_current R h2 i (Full i) (hFull i) j).
Local Notation Rescale r hr T := (@current_tangent_rescale R h2 n m 0 r hr T).
Local Notation H i j := (@hausdorff_measure R (XT i) j).
Local Notation p := (@analytic_blowup_time R n).
Local Notation hp := (@analytic_blowup_time_continuous R n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation h := (@analytic_blowup_product R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation Dh := (@analytic_blowup_differential R n).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation bd := (@current_boundary R h2 d m (Full d) (hFull d)).
Local Notation Rep j := (@is_integration_representable_current R h2 d j (Full d) (hFull d)).
Local Notation Pos := (@current_slice_strict_superlevel R d (Full d) p 0).
Local Notation Zero := (@current_slice_level R d (Full d) p 0).
Local Notation PosCut j S hS := (@current_measurable_restriction R h2 d j (Full d) (hFull d) S hS
  Pos (@current_slice_strict_superlevel_measurable R h2 d (Full d) (hFull d) p hp j S hS 0)).
Local Notation ZeroCut S hS := (@current_measurable_restriction R h2 d m (Full d) (hFull d) S hS
  Zero (@current_slice_level_measurable R h2 d (Full d) (hFull d) p hp m S hS 0)).
Local Notation Proper Z := (@is_current_proper_on_support R h2 d n m
  (Full d) (hFull d) (Full n) Z q Range).
Local Notation Img Z hz := (@CurrentPushforward.value R h2 d n m
  (Full d) (Full n) (hFull d) (hFull n) Z q Range hq hz).

Variables (U S0 : set (XT n)) (a : X n).
Variables (f : 'I_(n-m) -> X n -> R) (g : X n -> R).
Hypothesis hP : @is_functional_analytic_presentation R n m U S0 f g.
Hypothesis ha : S0 a.
Local Notation B := (@connected_component (XT n) S0 a).
Hypotheses (hCB : compact (closure B)) (hBU : closure B `<=` U).
Variable D0 : X n -> 'I_(n-m) -> Hom (X n) R^o.
Hypothesis hD0 : forall x, U x -> forall i,
  has_norm_differential (N n) (fun s : R^o => `|s|) U (f i) x (D0 x i).
Local Notation eta := (@analytic_block_field R h2 n m hP.1 D0 B).
Variable T : C n m.
Hypothesis hT : @is_submanifold_orientation_current R h2 n m (Full n) (hFull n) B eta T.
Local Notation A := [set w : XT d | 0<p w /\ B (h w)].
Local Notation V := (h @^-1` U).
Local Notation S' := [set w : XT d | S0 (h w) /\ p w<>0].
Local Notation F := (fun i w => f (cast_ord (@analytic_blowup_codimension n m) i) (h w)).
Local Notation G := (fun w => g (h w) * p w).
Local Definition centred_blowup_differential (w : X d) (i : 'I_(d-m.+1)) :=
  hom_comp (D0 (h w) (cast_ord (@analytic_blowup_codimension n m) i)) (Dh w).
Local Notation D := centred_blowup_differential.

(** Source for [analytic_centred_blowup]: the compact block case
    of Federer 4.3.18, pp. 458–459, with the original trace
    construction and all positive rescaling parameters. *)
Theorem analytic_centred_blowup :
  exists Q : C n m, Ana n m Q /\ @is_oriented_current_cone R h2 n m Q /\
    @is_current_local_flat_limit_at_infinity R h2 n m (fun r hr => Rescale r hr T) Q.
Proof.
have hmd : (m.+1<=d)%N by rewrite add1n ltnS; exact: hP.1.
have hStratum := (@functional_analytic_presentation_exists R n m U S0).2
  (ex_intro _ f (ex_intro _ g hP)).
have hBM := @euclidean_submanifold_component R n m 1%N S0 a
  (analytic_submanifold_class_one (functional_analytic_submanifold_analytic hStratum)).
have hEta := @analytic_block_component_orienting R n m h2 U S0 a f g hP hP.1 D0 hm hD0.
have hF : (H n m B < +oo)%E :=
  @analytic_block_compact_hausdorff_finite R n m U S0 a f g hP ha hCB hBU.
have hBF (K : set (XT n)) : compact K -> K `<=` Full n -> (H n m (B `&` K)< +oo)%E.
  move=> _ _.
  have hIn : B `&` K `<=` B := fun x hx => hx.1.
  have hLe : (H n m (B `&` K) <= H n m B)%E :=
    @measure_mono R (XT n) (H n m) (@hausdorff_measure_is_measure R (XT n) m) _ _ hIn.
  exact (le_lt_trans hLe hF).
have hD0I x : B x -> finite_independent (D0 x).
  move=> hx; exact: (@analytic_block_independent R n m U S0 f g hP D0 hD0 x
    (@connected_component_sub (XT n) S0 a x hx)).
have hPX := @analytic_blowup_block_presentation R n m U S0 f g hP.
have hDX := @analytic_blowup_block_differentials R n m U S0 f g hP D0 hD0.
have hDI w : A w -> finite_independent (D w).
  move=> [ht hw].
  have hW : S' w.
    split; first exact: (@connected_component_sub (XT n) S0 a (h w) hw).
    by move=> e0; move: ht; rewrite e0 ltxx.
  exact: (@analytic_block_independent R d m.+1 V S' F G hPX _ hDX w hW).
have [hAM [hAC [hAF [xi [S [hXi [hS [hSA [hSupp hAt]]]]]]]]] :=
  @analytic_current_blowup_chain R h2 n m U S0 a f g hP ha hBU D0 hD0 hmd.
have hSPos w : Spt d m.+1 S w -> 0 <= p w.
  have hClosed : @closed (XT d) [set x | 0<=p x] :=
    @real_closed_upper_level_closed R (XT d) p 0 hp.
  have hAP : A `<=` [set w | 0<=p w] by move=> x hx; exact: ltW hx.1.
  have hCl := @closureS (XT d) A _ hAP.
  rewrite -((@closure_id (XT d) _).1 hClosed) in hCl.
  by move=> hw; exact: (hCl w (hSupp w hw)).
have hInv r (hr : 0<r) : @analytic_blowup_action_image R h2 n m.+1 r hr S = S.
  exact: (@analytic_blowup_oriented_current_invariant R h2 n m.+1 B xi hXi hAM hAC hAF (ltn0Sn m) S hS r hr).
pose hSB := @analytic_blowup_boundary_representable R h2 n m S hSA.
pose P := ZeroCut (bd S) hSB.
have [hProj [hAna hCone]] := @analytic_blowup_boundary_cone R h2 n m S hSA hSPos hInv.
pose Q := - Img P hProj.
exists Q; split; first exact hAna.
split; first exact hCone.
apply: (@analytic_blowup_time_limit R h2 n m 0 T Q hCone)=> W hW hWC δ hd.
have [r [hr [hO [hOC hWO]]]] := @analytic_blowup_cut_geometry R n W hWC.
pose O := @metric_open_ball R (XT d) 0 r.
have [hSRep [hOD [hRA [hRI [hRC [hRS hGerm]]]]]] :=
  @analytic_chain_compact_ball_cut R h2 d m.+1 S (0 : XT d) r hSA hr.
pose OD := @set_val (X d) (Full d) @^-1` O.
pose F0 := @current_measurable_restriction R h2 d m.+1 (Full d) (hFull d) S hSRep OD hOD.
have hN0 := @integral_current_is_normal R h2 d m.+1 (Full d) (hFull d) F0 hRI.
pose hRep0 := hN0.1.1.
pose hBd0 := hN0.1.2.
have hRect0 := @integral_current_is_rectifiable R h2 d m.+1 (Full d) (hFull d) F0 hRI.
have hIntB : Int d m (bd F0).
  have [K hK] := hRI.
  exists K; exact: (@integral_current_boundary_supported R h2 d (Full d) (hFull d) K m F0 hK).
have hRectB := @integral_current_is_rectifiable R h2 d m (Full d) (hFull d) (bd F0) hIntB.
have ePos : PosCut m.+1 F0 hRep0 = F0.
  exact: (@submanifold_orientation_cut_carried R h2 d m.+1 (Full d) (hFull d) A xi
    (subsetT A) hAM hAF hXi S hS hSRep OD Pos hOD hRep0
    (@current_slice_strict_superlevel_measurable R h2 d (Full d) (hFull d) p hp m.+1 F0 hRep0 0)
    (fun x hx => hx.1)).
have hFPos w : Spt d m.+1 F0 w -> 0<=p w by move=> hw; exact: hSPos w (hRS w hw).
have hFSB w : Spt d m (bd F0) w -> 0<=p w by move=> hw; apply: hFPos; exact: current_boundary_support_subset hw.
have hSSB w : Spt d m (bd S) w -> 0<=p w by move=> hw; apply: hSPos; exact: current_boundary_support_subset hw.
have hCutDiff : Spt d m (bd F0-bd S) `<=` ~` O.
  rewrite -linearB.
  have eN : F0-S = -(S-F0) by rewrite opprB.
  move=> w hw.
  have hMem := @current_boundary_support_subset R h2 d m (Full d) (hFull d) (F0-S) w hw.
  rewrite eN current_support_negate in hMem.
  exact: (hGerm w hMem).2.
have hTd := @analytic_blowup_trace_germ R h2 n m (bd F0) (bd S) hBd0 hSB O hO hOC hFSB hSSB hCutDiff.
pose P0 := ZeroCut (bd F0) hBd0.
have eP0 : bd F0-PosCut m (bd F0) hBd0 = P0 :=
  @analytic_chain_zero_level_restriction R h2 d m (Full d) (hFull d) p hp (bd F0) hBd0 hFSB.
have [_ hP0S] := @analytic_blowup_zero_boundary_trace_conditions R h2 n m F0 hRA hFPos.
have hRp0 : Spt d m P0 `<=` [set w | p w=0].
  have eRep := Prop_irrelevance (@analytic_blowup_boundary_representable R h2 n m F0 hRA) hBd0.
  by move: hP0S; rewrite /analytic_blowup_zero_boundary_trace eRep.
have [_ hPS] := @analytic_blowup_zero_boundary_trace_conditions R h2 n m S hSA hSPos.
pose hp0 := @analytic_blowup_trace_germ_proper R h2 n m P0 hRp0.
have hI0 : ((0:R)<=0) && ((0:R)<=1) :=
  introT andP (conj (lexx (0:R)) (@ler01 R)).
have hQG := @analytic_blowup_trace_germ_project R h2 n m P0 P hp0 hProj O W hRp0 hPS hTd
  (fun x hx => @hWO 0 x hI0 hx).
have hSlices := @analytic_blowup_positive_slice R h2 n m hm hP.1 hmd B O hO hOC D0
  T S hBM hAM hBF hAF hD0I hDI hEta hT xi hXi hS hAt hSRep hOD hN0 hRep0 hBd0.
have hPass := @analytic_blowup_slab_passage R h2 n m T F0 hRep0 hBd0 hRect0 hRectB ePos.
move: hp0 hQG; rewrite -eP0=> hp0 hQG.
exact: (hPass hp0 Q W O hQG hWO hSlices δ hd).
Qed.
End AnalyticCentredBlowup.
