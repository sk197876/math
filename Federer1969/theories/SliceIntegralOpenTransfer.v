(** Federer (1969), 4.3.6, p. 443: for the integral-current
    clause in an open U, extend the map near the compact
    index and use the identity inclusion on currents.
    Restrict the ambient slice back to U. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  CurrentOpenRestriction CurrentLipschitzCompactImage CurrentLipschitzGlobalPlateau
  CurrentFlatLipschitzPushforwardSealed FlatCurrentsUP FlatCurrentFinite
  FlatChainLocalisationTransfer RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions
  LipschitzUP LipschitzBasic LipschitzNeighbourhoodRetractUP MetricLocalLipschitzComposition
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MapSliceDefinition MapSliceImage SlicePropertiesImageSlice SlicePropertiesDegreeLocal
  SliceIntegralOpenClasses.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralOpenTransfer.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation hUF := (fun (x : X) (_ : U x) => Logic.I).
Local Notation KF := (@current_compact_index_in_open R N U Full K (fun _ _ => Logic.I)).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation CF d := (@current_space R h2 N Full hFull d).
Local Notation Int d := (@is_integral_current_supported_in R h2 N U hU d K).
Local Notation IntF d := (@is_integral_current_supported_in R h2 N Full hFull d KF).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatF d := (@is_flat_current R h2 N d Full hFull).
Local Notation hId := (@flat_chain_localisation_identity_lipschitz R N U hU).
Local Notation push d T hT := (@CurrentFlatLipschitzPushforward.value R h2
  N N d U Full hU hFull (fun x : X => x) hUF hId T hT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Slice f hf T hT := (@map_slice R h2 N n k U hU f hf T hT).
Local Notation SliceF f hf T hT := (@map_slice R h2 N n k Full hFull f hf T hT).

(** Source for [slice_integral_open_from_ambient]: the integral
    clause of Federer 4.3.6, p. 443, on an open domain follows
    from the ambient clause by applying the slice image law of
    4.3.2(7), pp. 438, 440, to the identity inclusion. *)
Lemma slice_integral_open_from_ambient (f : X -> Y)
    (hf : @is_locally_metric_lipschitz R XT YT U f)
    (T : C (k+n)) (hT : Flat (k+n) T) :
  (forall (F : X -> Y) (hF : @is_metric_lipschitz R XT YT Full F)
      (Q : CF (k+n)) (hQ : FlatF (k+n) Q),
    @is_metric_lipschitz_neighbourhood_retract R XT Full (smooth_compact_carrier KF) ->
    IntF (k+n) Q ->
    measure_almost_everywhere Leb [set y |
      IntF k (SliceF F (metric_lipschitz_is_local hF) Q hQ y)]) ->
  @is_metric_lipschitz_neighbourhood_retract R XT U (smooth_compact_carrier K) ->
  Int (k+n) T ->
  measure_almost_everywhere Leb [set y | Int k (Slice f hf T hT y)].
Proof.
move=> hAmbient hRet hInt.
have hTR := integral_current_is_rectifiable_supported hInt.
have hTK := rectifiable_current_flat_supported hTR.
have [F [W [L [hW [hKW [hWU [hEq [hL [hLip _]]]]]]]]] :=
  @current_lipschitz_global_plateau_exists R N n U hU K f hf.
have hF : @is_metric_lipschitz R XT YT Full F.
  apply: (@metric_lipschitz_of_bound R XT YT Full F L).
  split; first exact: ltW hL.
  by move=> x y _ _; exact: hLip.
pose hFL := metric_lipschitz_is_local hF.
pose hFC := @metric_local_lipschitz_composition R XT XT YT U Full
  (fun x : X => x) F hUF hId hFL.
pose Q := push (k+n) T hT.
have hQI : IntF (k+n) Q := slice_integral_open_push_integral hT hInt.
have hQF : FlatF (k+n) Q := ex_intro _ KF
  (rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hQI)).
have hSame y : Slice f hf T hT y = Slice F hFC T hT y.
  apply: (@slice_degree_slice_agreement R h2 N n k U hU f F hf hFC T hT).
  move=> x hx; symmetry; apply: hEq; apply: hKW.
  exact: (flat_current_supported_support hTK hx).
have hPush := @federer_4_3_2_7_slice R h2 N N n k U hU Full hFull
  (fun x : X => x) hUF hId F hFL K T hTK hT hQF.
have hSlice := hAmbient F hF Q hQF
  (@slice_integral_ambient_retract R N U hU K hRet) hQI.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hPush hSlice))=> y [[hZ hZEq] hZI].
change (IntF k (SliceF F hFL Q hQF y)) in hZI.
have hRes := @slice_integral_open_restrict_integral R h2 N U hU K k _ hZI.
rewrite -hZEq (@flat_chain_localisation_push_restriction R h2 N U Full hU hFull hUF
  k _ hZ) in hRes.
change (Int k (Slice f hf T hT y)).
by rewrite hSame.
Qed.
End SliceIntegralOpenTransfer.
