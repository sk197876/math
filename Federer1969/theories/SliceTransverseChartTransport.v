(** Federer (1969), 4.3.11, p. 449: transport the prescribed-level
    result from a submersion chart. The normalized ball quotients
    commute with the chart map by 4.3.2(7), p. 438. Their uniform
    mass bound extends weak convergence to the continuous pullbacks
    used in 4.1.14, p. 372. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm AlternatingForms AlternatingDual SmoothCompactSet SmoothTestSpaces
  SmoothTestEvaluation CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentMassSealed
  CurrentCoefficientNorms CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentOriginalBallFormula CurrentLoneOriginalAgreement NormalisedCurrentSealed
  CurrentClassOnePullbackApproximation CurrentFlatLipschitzClassOneAction CurrentMapDifferential
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed LipschitzUP MetricLocalLipschitzComposition
  EuclideanLebesgueDimensions EuclideanBallVolume MapSliceBallForm MapSliceCurrent
  MapSliceDefinition MapSliceContinuity MapSliceSliceLaws
  SlicePropertiesImageContraction SlicePropertiesImageSlice PartialFunctionBasic
  SliceIteratedGraphContraction SliceTransverseContinuousTestLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartTransport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables d N n k : nat.
Local Notation m := (k+n)%N.
Local Notation E a := (R_n R a).
Local Notation A a := (A_m (E a) R^o k).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation NF a := (@current_form_comass R h2 a k).
Local Notation hNF a := (@current_form_comass_real_norm R h2 a k).
Variables (U : set (E d)) (V : set (E N)).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX d) U x.
Hypothesis hV : forall x, V x -> norm_domain_interior (NX N) V x.
Local Notation CV a := (@current_space R h2 N V hV a).
Local Notation C a := (@current_space R h2 d U hU a).
Local Notation F a := (@is_flat_current R h2 d a U hU).
Local Notation M := (@CurrentMass.value R h2 d k U hU).
Local Notation Rep := (@is_integration_representable_current R h2 d k U hU).
Local Notation RepV := (@is_integration_representable_current R h2 N k V hV).
Local Notation D := (@current_test_space R h2 N V hV k).
Local Notation tv := (@current_test_value R h2 N V hV k).
Local Notation cv := (@current_value R h2 N V hV k).
Local Notation spt := (@current_support R h2 d U hU k).
Variable G : E d -> E N.
Hypotheses (hGImage : forall x, U x -> V (G x))
  (hG : @is_locally_metric_lipschitz R (XT d) (XT N) U G)
  (hC : norm_class_one (NX d) (NX N) U G).
Local Notation push a := (@CurrentFlatLipschitzPushforward.value R h2 d N a U V hU hV G hGImage hG).
Variable H : E N -> E n.
Hypothesis hH : @is_locally_metric_lipschitz R (XT N) (XT n) V H.
Local Notation f := (fun x : E d=>H (G x)).
Local Notation hf := (@metric_local_lipschitz_composition R (XT d) (XT N) (XT n) U V G H hGImage hG hH).
Variable K : smooth_compact_set (hNX d) U.
Variable T : C m.
Hypothesis hTK : @is_flat_current_supported_in R h2 d m U hU K T.
Let hTF : F m T := ex_intro _ K hTK.
Let hPushT := (@CurrentFlatLipschitzPushforward.laws R h2 d N m U V hU hV G hGImage hG T hTF).1.
Variable z : E n.
Local Notation Ball r := (@map_slice_ball_form R h2 n z r).
Local Notation Zeta r := (@map_slice_form_contraction R h2 d n k U hU f hf T hTF (Ball r)).
Local Notation Q r := (@map_slice_ball_quotient R h2 d n k U hU f hf T hTF z r).
Local Notation QV r := (@map_slice_ball_quotient R h2 N n k V hV H hH (push m T hTF) hPushT z r).
Local Notation Body a Z W hW :=
  (@current_representation_lone_integral R h2 a k Z _ W
    (@NormalisedCurrent.measure R h2 a k Z _ W hW)
    (@NormalisedCurrent.auxiliary_density R h2 a k Z _ W hW)
    (@NormalisedCurrent.laws R h2 a k Z _ W hW)).
Local Notation Total a Z phi :=
  (partial_function_total (fun x : current_domain R a Z=>(phi (set_val x):real_norm_metric_space (hNF a)))).

Variable S : C k.
Hypothesis hSF : F k S.
Variables a r0 : R.
Hypotheses (ha : 0<=a) (hr0 : 0<r0) (hMS : (M S<=a%:E)%E)
  (hSS : spt S `<=` smooth_compact_carrier K)
  (hMQ : forall r, 0<r -> r<r0 -> (M (Q r)<=a%:E)%E)
  (hSQ : forall r, 0<r -> r<r0 -> spt (Q r) `<=` smooth_compact_carrier K).

(** Source for [slice_transverse_chart_transport]: the chart change
    at every prescribed level in Federer 4.3.11, p. 449, with weak
    convergence from 4.3.1, p. 437. *)
Theorem slice_transverse_chart_transport :
  @is_map_slice_at R h2 d n k U hU f hf T hTF z S ->
  @is_map_slice_at R h2 N n k V hV H hH (push m T hTF) hPushT z (push k S hSF).
Proof.
move=> hWeak psi.
have hPhi : norm_class_zero (NX N) (NF N) V (tv psi).
  exact: (norm_class_continuous
    (@smooth_test_value_smooth R (E N) (A N) (NX N) (NF N) (hNX N) (hNF N) V
      (@current_smooth_space R h2 N V hV k) (@current_smooth_value R h2 N V hV k)
      (@current_smooth_space_laws R h2 N V hV k) psi 0%N)).
pose phi x := A_m_dual (hom_as_linear (@current_map_differential R d N U G x)) (tv psi (G x)).
have hPhi0 := @current_class_one_continuous_pullback R h2 d N k U V G hC hGImage (tv psi) hPhi.
have hRep (W : C k) : (M W< +oo)%E -> Rep W :=
  @current_finite_mass_representation R h2 d k U hU W.
have hAction (W : C k) (hWF : F k W) (hWM : (M W< +oo)%E) :
    cv (push k W hWF) psi = Body d U W (hRep W hWM) (Total d U phi).
  have [hFinite hA] := @current_flat_lipschitz_class_one_continuous_action R h2 d N k
    U V hU hV G hGImage hG hC W hWF hWM.
  pose P := push k W hWF.
  pose hPR := @current_finite_mass_representation R h2 N k V hV P hFinite.
  have eL := @current_lone_extension_original R h2 N k V hV P
    (@NormalisedCurrent.measure R h2 N k V hV P hPR)
    (@NormalisedCurrent.auxiliary_density R h2 N k V hV P hPR)
    (@NormalisedCurrent.laws R h2 N k V hV P hPR) psi.
  exact: eq_trans (esym eL) (hA (hRep W hWM) hPR (tv psi) hPhi).2.2.
pose hSFm := le_lt_trans hMS (ltry a).
pose hSR := hRep S hSFm.
move=> eps he.
have [delta [hd hD]] := @slice_transverse_continuous_test_limit R h2 d k U hU K
  (fun r=>Q r) S a r0 ha hr0 hSR hMS hSS hMQ hSQ hWeak phi hPhi0 eps he.
exists (Num.min r0 delta); split; first by rewrite lt_min hr0 hd.
move=> r hr; rewrite lt_min=> /andP [hrB hrD].
pose hB := @map_slice_ball_form_baire R h2 n z r.
pose hZ := (ex_intro _ K (@federer_4_3_1_flat R h2 d n U hU f hf k K T hTF (Ball r) hB hTK)
  : F k (Zeta r)).
pose hQ := (ex_intro _ K (@slice_flat_member_scale R h2 d k U hU K
  (euclidean_unit_ball_volume R n*r^+n)^-1 (Zeta r)
  (@federer_4_3_1_flat R h2 d n U hU f hf k K T hTF (Ball r) hB hTK)) : F k (Q r)).
have eQ : QV r = push k (Q r) hQ.
  rewrite /map_slice_ball_quotient -(@federer_4_3_2_7_contraction R h2 d N k U hU V hV G
    hGImage hG n H hH T hTF (Ball r) hZ hPushT hB).
  exact: esym (@slice_push_scale R h2 d N U hU V hV G hGImage hG k
    (euclidean_unit_ball_volume R n*r^+n)^-1 (Zeta r) hZ hQ).
pose hQM := le_lt_trans (@hMQ r hr hrB) (ltry a).
rewrite eQ (@hAction (Q r) hQ hQM) (@hAction S hSF hSFm).
exact: (@hD r hr hrD (hRep (Q r) hQM)).
Qed.

(** Source for [slice_transverse_chart_transport_agreement]: in the
    coordinates of Federer 4.3.11, p. 449, the first-block projection
    equals the original composed map on the chart domain. The test
    identity of 4.3.1, p. 435, only uses the map on that domain. *)
Corollary slice_transverse_chart_transport_agreement (p : E d->E n)
    (hp : @is_locally_metric_lipschitz R (XT d) (XT n) U p) :
  (forall x,U x -> p x=f x) ->
  @is_map_slice_at R h2 d n k U hU p hp T hTF z S ->
  @is_map_slice_at R h2 N n k V hV H hH (push m T hTF) hPushT z (push k S hSF).
Proof.
move=> hEq hAt.
apply: slice_transverse_chart_transport=> psi.
have eQ r : @map_slice_ball_quotient R h2 d n k U hU p hp T hTF z r=Q r.
  rewrite /map_slice_ball_quotient.
  by rewrite (@slice_iterated_contraction_domain_agreement R h2 d n k U hU p f hp hf T hTF
    (Ball r) hEq (map_slice_ball_form_baire h2 z r)).
have h := hAt psi.
have e : (fun r=>@current_value R h2 d U hU k
    (@map_slice_ball_quotient R h2 d n k U hU p hp T hTF z r) psi) =
    (fun r=>@current_value R h2 d U hU k (Q r) psi).
  by apply: funext=> r; rewrite eQ.
by rewrite e in h.
Qed.
End ChartTransport.
