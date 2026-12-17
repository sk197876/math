(** Federer (1969), 4.3.11, p. 449: the support of a compact
    coordinate calculation lies in the chart. The global extensions
    of the chart give the same image as its open restriction by
    4.1.14, p. 371. The ball contractions restrict by 4.3.1,
    pp. 435–437, and image them by 4.3.2(7), p. 438. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassOneRestriction HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormOpenDomainLaws LipschitzUP MetricLocalLipschitzComposition
  CurrentSpaces CurrentMassSealed FlatCurrentsUP SmoothCompactSet
  CurrentFlatOpenRestriction CurrentFlatSupportNeighbourhoodRestriction
  CurrentOpenRestriction CurrentOpenRestrictionMass CurrentOpenRestrictionSupport
  CurrentApproximationOpenRestriction CurrentFlatLipschitzSourceNeighbourhood
  CurrentFlatLipschitzPushforwardSealed EuclideanBallVolume MapSliceBallForm MapSliceCurrent MapSliceDefinition MapSliceSliceLaws
  SlicePropertiesOpenContraction SliceIteratedGraphContraction
  SliceTransverseOpenSlice SliceTransverseChartTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinatePush.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables d N n k : nat.
Local Notation m := (k+n)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U := (fun _ : E d=>True).
Local Notation hU := (fun (x : E d) (_:True)=>@norm_full_domain_interior R (E d) (NX d) x).
Variables (W : set (E d)) (V : set (E N)).
Hypotheses (hW : forall x, W x -> norm_domain_interior (NX d) W x)
  (hV : forall x, V x -> norm_domain_interior (NX N) V x).
Local Notation hWU := (fun (x : E d) (_:W x)=>Logic.I).
Local Notation C a := (@current_space R h2 d U hU a).
Local Notation M := (@CurrentMass.value R h2 d k U hU).
Local Notation spt a := (@current_support R h2 d U hU a).
Local Notation sptW a := (@current_support R h2 d W hW a).
Local Notation Res a := (@current_open_restriction R h2 d a W U hW hU hWU).
Local Notation FW a := (@is_flat_current R h2 d a W hW).
Variables (p : E d->E n) (G : E d->E N) (f : E N->E n).
Hypotheses (hp : @is_locally_metric_lipschitz R (XT d) (XT n) U p)
  (hGImage : forall x, U x -> V (G x))
  (hG : @is_locally_metric_lipschitz R (XT d) (XT N) U G)
  (hGC : norm_class_one (NX d) (NX N) U G)
  (hf : @is_locally_metric_lipschitz R (XT N) (XT n) V f)
  (hAgree : forall x, W x -> p x=f (G x)).
Local Notation local a g hg := (@metric_local_lipschitz_domain_restriction R
  (XT d) (XT a) U W g hWU hg).
Local Notation pW := (local n p hp).
Local Notation GW := (local N G hG).
Local Notation hGI := (fun (x : E d) (_ : W x)=>@hGImage x Logic.I).
Local Notation hComposition := (@metric_local_lipschitz_composition R
  (XT d) (XT N) (XT n) W V G f hGI GW hf).
Local Notation push a := (@CurrentFlatLipschitzPushforward.value R h2 d N a
  U V hU hV G hGImage hG).
Local Notation pushW a := (@CurrentFlatLipschitzPushforward.value R h2 d N a
  W V hW hV G hGI GW).
Variable K : smooth_compact_set (hNX d) W.
Local Notation A := (smooth_compact_carrier K).
Variable T : C m.
Variable S : C k.
Hypotheses (hT : @is_flat_current R h2 d m U hU T)
  (hS : @is_flat_current R h2 d k U hU S)
  (hTK : spt m T `<=` A) (hSK : spt k S `<=` A)
  (hTR : @is_flat_current_supported_in R h2 d m W hW K (Res m T)).
Variable z : E n.
Variables a r0 : R.
Local Notation Q r := (@map_slice_ball_quotient R h2 d n k U hU p hp T hT z r).
Hypotheses (ha : 0<=a) (hr0 : 0<r0) (hSM : (M S<=a%:E)%E)
  (hQM : forall r, 0<r -> r<r0 -> (M (Q r)<=a%:E)%E)
  (hQK : forall r, 0<r -> r<r0 -> spt k (Q r) `<=` A).
Local Notation hPush := (@CurrentFlatLipschitzPushforward.laws R h2 d N m
  U V hU hV G hGImage hG T hT).1.

(** Source for [slice_transverse_coordinate_push]: the normalized
    coordinate slice and the original slice agree after the chart
    change at each prescribed level in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_coordinate_push :
  @is_map_slice_at R h2 d n k U hU p hp T hT z S ->
  @is_map_slice_at R h2 N n k V hV f hf (push m T hT) hPush z (push k S hS).
Proof.
move=> hAt.
have hTW : spt m T `<=` W := subset_trans hTK (smooth_compact_in_domain K).
have hSW : spt k S `<=` W := subset_trans hSK (smooth_compact_in_domain K).
pose hSF := (@flat_current_support_neighbourhood_restriction R h2 d k U W hU hW hWU S hS hSW).1.
pose hTF := (ex_intro _ K hTR : FW m (Res m T)).
have hAtW := @slice_transverse_open_slice R h2 d n k U W hU hW hWU p hp T hT hTF hTW z S hAt.
have hGCW : norm_class_one (NX d) (NX N) W G.
  have [D hD] := hGC.
  exists D.
  exact: (@norm_class_one_field_open_restriction R (E d) (E N) (NX d) (NX N) U W G D hWU hW hD).
have hSKW : sptW k (Res k S) `<=` A.
  move=> x hx.
  apply: hSK.
  exact: (@current_open_restriction_support_subset R h2 d k W U hW hU hWU S x hx).
have hSMW : (@CurrentMass.value R h2 d k W hW (Res k S)<=a%:E)%E.
  exact: (le_trans (@current_open_restriction_mass_bound R h2 d k W U hW hU hWU S) hSM).
pose QW r := @map_slice_ball_quotient R h2 d n k W hW (fun x=>f (G x)) hComposition
  (Res m T) hTF z r.
have hEq r : QW r=Res k (Q r).
  pose B := @map_slice_ball_form R h2 n z r.
  pose Z := @map_slice_form_contraction R h2 d n k U hU p hp T hT B.
  pose ZW := @map_slice_form_contraction R h2 d n k W hW (fun x=>f (G x)) hComposition
    (Res m T) hTF B.
  have e1 := @slice_open_form_contraction R h2 d n k U W hU hW hWU p hp T hT hTF
    B (map_slice_ball_form_baire h2 z r) hTW.
  have e2 := @slice_iterated_contraction_domain_agreement R h2 d n k W hW
    (fun x=>f (G x)) p hComposition pW (Res m T) hTF B
    (fun x hx=>esym (@hAgree x hx)) (map_slice_ball_form_baire h2 z r).
  have eZ : ZW=Res k Z := etrans e2 e1.
  change ((euclidean_unit_ball_volume R n*r^+n)^-1*:ZW =
    Res k ((euclidean_unit_ball_volume R n*r^+n)^-1*:Z)).
  by rewrite (linZ (hom_linear (Res k))) eZ.
have hQMW r : 0<r -> r<r0 -> (@CurrentMass.value R h2 d k W hW (QW r)<=a%:E)%E.
  move=> hr hrB; rewrite hEq.
  exact: (le_trans (@current_open_restriction_mass_bound R h2 d k W U hW hU hWU (Q r))
    (@hQM r hr hrB)).
have hQKW r : 0<r -> r<r0 -> sptW k (QW r) `<=` A.
  move=> hr hrB; rewrite hEq=> x hx.
  exact: (@hQK r hr hrB x
    (@current_open_restriction_support_subset R h2 d k W U hW hU hWU (Q r) x hx)).
have hAtPush := @slice_transverse_chart_transport_agreement R h2 d N n k W V hW hV G hGI GW hGCW
  f hf K (Res m T) hTR z (Res k S) hSF a r0 ha hr0 hSMW hSKW hQMW hQKW p pW hAgree hAtW.
have eT := @current_flat_lipschitz_pushforward_open_restriction R h2 d N m U W V hU hW hV hWU
  G hGImage hG T hT hTW hTF.
have eS := @current_flat_lipschitz_pushforward_open_restriction R h2 d N k U W V hU hW hV hWU
  G hGImage hG S hS hSW hSF.
pose hPred (Z : @current_space R h2 N V hV m)
    (L : @current_space R h2 N V hV k) :=
  forall hZ : @is_flat_current R h2 N m V hV Z,
    @is_map_slice_at R h2 N n k V hV f hf Z hZ z L.
have hWPred : hPred (pushW m (Res m T) hTF) (pushW k (Res k S) hSF).
  rewrite /hPred=> hZ.
  exact: (@map_slice_at_proof_independent R h2 N n V hV f hf k _ _ hZ z _ hAtPush).
exact: (eq_ind_r (fun Z=>hPred Z (push k S hS))
  (eq_ind_r (hPred (pushW m (Res m T) hTF)) hWPred eS) eT hPush).
Qed.
End CoordinatePush.
