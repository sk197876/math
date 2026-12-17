(** Federer (1969), 4.3.18, p. 459. Applying the spatial
    projection to the lifted current on the fixed time fibre
    recovers the original spatial current. The pushforward
    composition here is 4.1.7, p. 359. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanOneCoordinate EuclideanBlockLinearMaps NormRegularity NormClassZeroTopology
  ExteriorGrading ExteriorMaps CurrentSpaces CurrentEuclideanLinearSmooth
  CurrentOpenIdentitySmooth CurrentLipschitzPushforwardSmooth CurrentPushforwardSealed
  CurrentPushforwardDataIndependence CurrentPushforwardSupport CurrentProperSupport
  CurrentCompactMapProper CurrentSupportGeometry CurrentCartesianPointInclusion
  CurrentSplitMapProperSupport CurrentRectifiableSourceUP CurrentRectifiableFieldUP
  CurrentRectifiableSourceSupport CurrentTangentProperComposition SmoothCompactSet
  AnalyticBlowupTimeFibreCurrent AnalyticCurrentBlowupMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupProjectedFibre.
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
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation Spt i := (@current_support R h2 i (Full i) (hFull i) m).
Local Notation Proper i j P f := (@is_current_proper_on_support R h2 i j m
  (Full i) (hFull i) (Full j) P f (Range i)).
Local Notation Img i j P f hf hp := (@CurrentPushforward.value R h2 i j m
  (Full i) (Full j) (hFull i) (hFull j) P f (Range i) hf hp).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation e := (@euclidean_one_embed R).
Local Notation I := (@euclidean_last_injection_map R 1 n).
Variable t : R.
Local Notation J := (@analytic_blowup_pair R n t).
Local Notation hJ := (@current_cartesian_point_inclusion_smooth R 1 n (Full n) (hFull n) (e t)).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation Src i f := (@is_current_rectifiable_source R h2 i m (Full i) (hFull i) f).

(** Source for [analytic_blowup_projected_fibre]: the spatial
    image of the time fibre of Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_projected_fibre (K : smooth_compact_set (hN n) (Full n))
    (g : X n -> exterior_power (X n) m) (T : C n) (S : C d) :
  @is_current_rectifiable_field R h2 n m (Full n) K g -> Src n g T ->
  Src d (fun w => if pselect (p w=t) then exterior_power_map (hom_as_linear I) m (g (q w)) else 0) S ->
  exists hp : Proper d n S q, Img d n S q hq hp = T.
Proof.
move=> hG hT hS.
have hK := @current_rectifiable_source_support R h2 n m (Full n) (hFull n) K g T hG hT.
have hCT := @current_support_compact_bound R h2 n m (Full n) (hFull n) K T hK.
have hJC := norm_class_continuous (hJ 0%N).
have hpJ := @current_compact_map_proper R h2 n d m (Full n) (Full d) (hFull n)
  T J (Range n) hJC hCT.
have eS := @analytic_blowup_time_fibre_inclusion_current R h2 n m t g T S hT hS hpJ.
have hBound := @current_pushforward_support_image R h2 n d m (Full n) (Full d) (hFull n) (hFull d)
  T J (Range n) hJ hpJ.
have hKL : @compact (XT d) (J @` smooth_compact_carrier K).
  apply: continuous_compact (smooth_compact_is_compact K); apply: continuous_subspaceT=> x.
  exact: (@norm_class_zero_continuous_at R (X n) (X d) (N n) (N d)
    (hN n) (hN d) (Full n) J x hJC Logic.I).
pose L := @Build_smooth_compact_set R (X d) (N d) (hN d) (Full d)
  (J @` smooth_compact_carrier K) (subsetT _) hKL.
have hSL : Spt d S `<=` smooth_compact_carrier L.
  rewrite -eS; move=> w /hBound [x hx <-]; by exists x; [exact: hK x hx|].
have hCS := @current_support_compact_bound R h2 d m (Full d) (hFull d) L S hSL.
have hpQ := @current_compact_map_proper R h2 d n m (Full d) (Full n) (hFull d)
  S q (Range d) (norm_class_continuous (hq 0%N)) hCS.
exists hpQ.
have eMap : (fun x => q (J x)) = (fun x : X n => x).
  by apply: funext=> x; exact: (@analytic_blowup_pair_space R n t x).
have hi := @current_open_identity_smooth R n (Full n) (hFull n).
have hiP := @current_compact_map_proper R h2 n n m (Full n) (Full n) (hFull n)
  T (fun x => x) (Range n) (norm_class_continuous (hi 0%N)) hCT.
have hC : norm_class_all_orders (hN n) (hN n) (Full n) (fun x => q (J x)) by rewrite eMap.
have hpC : Proper n n T (fun x => q (J x)) by rewrite eMap.
move: hpQ; rewrite -eS=> hpQ.
rewrite (@current_tangent_proper_compose R h2 n d n m T J q hJ hq hC hpJ hpC hpQ).
move: hC hpC; rewrite eMap=> hC hpC.
exact: (@current_support_proper_identity_pushforward R h2 n m (Full n) (hFull n)
  (Range n) hC T hpC).
Qed.
End AnalyticBlowupProjectedFibre.
