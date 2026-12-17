(** Federer (1969), 4.3.18, p. 459. Once the compact cut
    has the same time-zero trace on the chosen spatial region
    and the correct positive-time slice there, the two shrinking
    slab masses control the local flat error. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanBlockLinearMaps CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentSupportGeometry CurrentSupportNegate CurrentEuclideanLinearSmooth CurrentDilation
  CurrentSlicesUP CurrentMeasurableRestriction CurrentSliceRelations
  NormalisedCurrentSealed CurrentProperSupport CurrentPushforwardSealed
  IntegralCurrentClassesUP MeasureUP MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure
  AnalyticCurrentBlowupMaps AnalyticBlowupTimeRegularity
  AnalyticBlowupSlabSmall AnalyticBlowupSlabProjection AnalyticBlowupSlabImage AnalyticBlowupTimeLimit
  CurrentTangentRescaling CurrentTangentRescaleOrigin LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSlabPassage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation Spt i j := (@current_support R h2 i (Full i) (hFull i) j).
Local Notation Rect j := (@is_rectifiable_current R h2 d (Full d) (hFull d) j).
Local Notation Rep j := (@is_integration_representable_current R h2 d j (Full d) (hFull d)).
Local Notation Mu j S hS := (@NormalisedCurrent.measure R h2 d j (Full d) (hFull d) S hS).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation hp := (@analytic_blowup_time_continuous R n).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation Level t := (@current_slice_level R d (Full d) p t).
Local Notation Pos := (@current_slice_strict_superlevel R d (Full d) p 0).
Local Notation PosCut j S hS := (@current_measurable_restriction R h2 d j (Full d) (hFull d) S hS
  Pos (@current_slice_strict_superlevel_measurable R h2 d (Full d) (hFull d) p hp j S hS 0)).
Local Notation bd := (@current_boundary R h2 d m (Full d) (hFull d)).
Local Notation Dil r hr T := (@current_dilation R h2 n m r hr T).
Local Notation Scale r hr T := (@current_tangent_rescale R h2 n m 0 r hr T).
Local Notation Near := (@local_flat_current_near R h2 n m (Full n) (hFull n)).
Local Notation Proper Z := (@is_current_proper_on_support R h2 d n m
  (Full d) (hFull d) (Full n) Z q Range).
Local Notation Img Z hz := (@CurrentPushforward.value R h2 d n m
  (Full d) (Full n) (hFull d) (hFull n) Z q Range hq hz).
Variables (T : C n m) (S : C d m.+1).
Variables (hS : Rep m.+1 S) (hB : Rep m (bd S)).
Hypotheses (hSR : Rect m.+1 S) (hBR : Rect m (bd S)) (ePos : PosCut m.+1 S hS = S).
Local Notation P := (bd S-PosCut m (bd S) hB).
Local Notation Plus t := (@current_slice_plus R h2 d m (Full d) (hFull d) p hp S hS hB t).
Variable hP : Proper P.
Variable Q : C n m.
Variables (W : set (XT n)) (O : set (XT d)).
Hypotheses
  (hTrace : Spt n m (Img P hP+Q) `<=` ~` W)
  (hContain : forall t x, 0<=t<=1 -> W x -> O (J t x))
  (hSlice : measure_almost_everywhere L [set t | forall (ht : 0<t) (ht' : 0<t^-1),
    Mu m.+1 S hS (Level t) = 0%E -> Mu m (bd S) hB (Level t) = 0%E ->
    exists hpZ : Proper (Plus t),
      Spt n m (Dil t^-1 ht' T-Img (Plus t) hpZ) `<=` ~` (J t @^-1` O)]).

(** Source for [analytic_blowup_slab_passage]: the local flat
    error estimate at almost every sufficiently small time in
    Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_slab_passage δ : 0<δ ->
  exists a : R, 0<a /\ measure_almost_everywhere L [set t | forall (ht : 0<t), t<a ->
    Near W δ (Scale t^-1 (analytic_blowup_time_inverse_positive ht) T - Q)].
Proof.
move=> hd.
have [a [ha hA]] := @analytic_blowup_small_slabs R h2 d m (Full d) (hFull d) p hp
  S hS hB hSR hBR δ hd ePos.
exists (Num.min a 1); split; first by rewrite lt_min ha ltr01.
apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_and hL hA hSlice)).
move=> t [htA htS] ht htMin.
move: htMin; rewrite lt_min=> /andP [htLt ht1].
have [ht0 [hb0 [hA' [hB' [eD hM]]]]] := htA ht htLt.
pose ht' := analytic_blowup_time_inverse_positive ht.
have [hpZ hZ] := htS ht ht' ht0 hb0.
have hpA := @analytic_blowup_slab_projection_proper R h2 n m _ hA'.
have hpB := @analytic_blowup_slab_projection_proper R h2 n m.+1 _ hB'.
have hZW : Spt n m (Dil t^-1 ht' T-Img (Plus t) hpZ) `<=` ~` W.
  move=> x hx hxW; apply: (hZ x hx).
  change (O (J t x)).
  have hI : 0<=t<=1 by rewrite (ltW ht) (ltW ht1).
  exact (@hContain t x hI hxW).
have hPW : Spt n m (Img P hP-(-Q)) `<=` ~` W by rewrite opprK.
have h := @analytic_blowup_slab_estimate R h2 n m (Plus t) P _ _
  hpZ hP hpA hpB (Dil t^-1 ht' T) (-Q) W δ hA' hB' eD hM hZW hPW.
change (Near W δ (Scale t^-1 ht' T - Q)).
rewrite (@current_tangent_rescale_at_zero R h2 m n t^-1 ht' T).
exact h.
Qed.
End AnalyticBlowupSlabPassage.
