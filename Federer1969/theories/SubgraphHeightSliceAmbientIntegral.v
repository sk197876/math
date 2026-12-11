(** Federer (1969), 4.5.9 (13), p. 489. The signed height slice
    integral on a compact ambient test equals the action of the
    last-coordinate contraction, by the local form of 4.3.2(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityLinearMaps
  NormDifferentialLinear NormFiniteLinearBound NormHigherCurveDerivativeUP
  InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanScalarCoordinateMaps
  EuclideanCoordinateForms AlternatingForms AlternatingDual AlternatingZero
  ScalarCoefficients Bilinear CurrentCoefficientNorms EuclideanNormClosedBalls
  MetricClosedBalls RealMetricBackground LipschitzUP LipschitzBasic
  NormMetricScaleContinuity
  BaireFunctions EuclideanLebesgueDimensions StieltjesDaniellIntegral
  LinearSubspaceRepresentationUP SmoothTestSubspaces
  SmoothFunctionSpaceUP SmoothFunctionSpaceLaws SmoothFunctionSupport
  SmoothTestSpaces
  SmoothTestEvaluation SmoothCompactSet CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation
  CurrentSupportGeometry CurrentSupportAgreement CurrentScalarCutoffs
  CurrentContraction CurrentTestFormProduct CurrentTestOutside
  CurrentDegreeTransport CurrentDegreeTransportSupport AlternatingProduct
  SmoothFormPullbackUP SmoothFormPullbackSealed
  FlatCurrentsUP FlatCurrentUnion MapSliceLocalFlat MapSliceDefinition
  MapSliceBallForm MapSliceImage MapSliceCurrent MapSliceSliceLaws
  SlicePropertiesIntegral MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP NormalTopSlab
  NormalTopSlabForm NormalTopForms NormalTopCutoff NormalTopCutoffBound
  SubgraphCutoffScalarLipschitz SubgraphHeightSliceMap
  SubgraphLocalHeightSliceIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSliceAmbientIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation NA := (@current_form_comass R h2 1 1).
Local Notation hNA := (@current_form_comass_real_norm R h2 1 1).
Local Notation abs := (fun r : R^o => `|r|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) =>
  norm_full_domain_interior NY y).
Local Notation C d := (@current_space R h2 N setT hU d).
Local Notation D d := (@current_test_space R h2 N setT hU d).
Local Notation DY := (@current_test_space R h2 1 Full hFull 1).
Local Notation E d := (@current_smooth_space R h2 N setT hU d).
Local Notation EY := (@current_smooth_space R h2 1 Full hFull 1).
Local Notation cv d := (@current_value R h2 N setT hU d).
Local Notation tvY := (@current_test_value R h2 1 Full hFull 1).
Local Notation ev d := (@current_smooth_value R h2 N setT hU d).
Local Notation evY := (@current_smooth_value R h2 1 Full hFull 1).
Local Notation supp d := (@current_test_support R h2 N d setT hU).
Local Notation csupp d := (@current_support R h2 N setT hU d).
Local Notation hE d := (@current_smooth_space_laws R h2 N setT hU d).
Local Notation hEY := (@current_smooth_space_laws R h2 1 Full hFull 1).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation lflat d := (@is_locally_flat_current R h2 N d setT hU).
Local Notation flat d := (@is_flat_current R h2 N d setT hU).
Local Notation cut d gamma T :=
  (@current_contraction R h2 N 0 d setT hU (inc 0 gamma) T).
Local Notation h := (@subgraph_height_map R n).
Local Notation hLocal := (@subgraph_height_map_local_lipschitz R n).
Local Notation hf := (@subgraph_height_map_smooth R n).
Local Notation height := (@normal_top_height R n).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation Omega := (@map_slice_volume_form R h2 1).
Local Notation beta j y := (@normal_top_cutoff R j.+1 (y ord0)).
Local Notation transport := (@current_degree_transport R h2 N setT hU
  (k + 1) (1 + k) (addnC k 1)).
Local Notation pull := (@SmoothFormPullback.operator R h2 N 1 1 setT
  Full hU hFull h (fun _ _ => I) hf).
Local Notation contr a T :=
  (@current_contraction R h2 N 1 k setT hU a (transport T)).
Local Notation last := (@normal_top_last_form R h2 n).
Local Notation local_slice T hT y :=
  (@map_slice_local R h2 N 1 k setT hU h hLocal T hT y).
Local Notation slice T hT y :=
  (@map_slice R h2 N 1 k setT hU h hLocal T hT y).
Local Notation e0 := (@euclidean_scalar_coordinate_map R 1 ord0).

(** Source for [subgraph_height_target_cutoff_test_exists]: the
    smooth compact scalar cutoff of 4.5.8, p. 481, times the volume
    form of R^1, used with 4.3.2(1), p. 438, in 4.5.9 (13), p. 489. *)
Local Lemma subgraph_height_target_cutoff_test_exists j :
  exists phi : DY, forall y, tvY phi y = beta j y *: Omega.
Proof.
pose L := @scalar_coefficient_linear_map R (A_m Y R^o 1) Omega.
have hL : norm_bounded_linear abs NA L.
  exists (NA Omega); split.
    exact: (real_seminorm_nonnegative hNA.1 Omega).
  move=> r; change (NA (r *: Omega) <= NA Omega * `|r|).
  by rewrite (real_seminorm_scale hNA.1) mulrC.
have hClass : norm_class_all_orders hNY hNA Full (fun y => L (beta j y)).
  move=> l; apply: (@norm_class_postcompose_linear R Y R^o _ NY abs NA
    hNY hAbs hNA Full _ L l hL).
  apply: (@norm_class_precompose_linear R Y R^o R^o NY abs abs
    hNY hAbs hAbs (fun _ : R^o => True) _ e0 l
    (@euclidean_scalar_coordinate_bounded R 1 ord0)).
  exact: normal_top_cutoff_class.
have [F hF] := smooth_function_evaluation_surjective hEY hClass.
pose r : R := 2 * j.+1%:R.
pose B := @metric_closed_ball R [the metricType R of YT] 0 r.
pose K := @Build_smooth_compact_set R Y NY hNY Full B (fun _ _ => I)
  (@euclidean_norm_closed_ball_compact R 1 0 r).
have [phi hPhi] : exists phi : DY, smooth_test_inclusion hEY phi = F.
  apply: (subspace_representation_full (smooth_test_space_laws hEY)).
  exists K; apply/(smooth_function_compact_support_iff hEY K F) => y hy.
  rewrite (hF y I); change (beta j y *: Omega = 0).
  suff -> : beta j y = 0 by rewrite scale0r.
  apply: normal_top_cutoff_outer; first exact: ltn0Sn.
  apply: ltW; rewrite ltNge; apply/negP => hr; apply: hy.
  rewrite /K /B /metric_closed_ball /= real_norm_metric_distanceE sub0r
    (real_seminorm_negate hNY.1) normal_top_line_norm.
  exact: hr.
exists phi => y.
change (evY (smooth_test_inclusion hEY phi) y = beta j y *: Omega).
by rewrite hPhi (hF y I).
Qed.

(** Source for [subgraph_height_target_cutoff_baire]: the scalar
    coefficient of the compact volume test for 4.3.2(1), p. 438, is
    bounded and Baire, by the cutoff bounds of 4.5.8, p. 481. *)
Local Lemma subgraph_height_target_cutoff_baire j :
  @is_slice_bounded_baire_function R 1 (fun y : Y => beta j y).
Proof.
split.
  have [L [hL hB]] := @subgraph_cutoff_scalar_lipschitz R.
  apply: continuous_baire_function.
  apply: (@metric_fixed_lipschitz_continuous R YT (real_line_metric R)
    _ (L / j.+1%:R)); first by rewrite divr_ge0 ?ltW // ler0n.
  move=> a b; rewrite real_line_metric_distanceE real_norm_metric_distanceE
    normal_top_line_norm !ffunE.
  change (`|beta j a - beta j b| <=
    (L / j.+1%:R) * `|a ord0 - b ord0|).
  exact: (hB j.+1 (a ord0) (b ord0) (ltn0Sn j)).
exists 1; split; first exact: ler01.
move=> y; have /andP [h0 h1] := @normal_top_cutoff_range R j.+1 (y ord0).
by rewrite (ger0_norm h0).
Qed.

(** Source for [subgraph_height_target_pullback]: the smooth
    pullback of a scalar-weighted volume form along the height map
    of 4.5.9 (13), p. 489, is that weight times the last covector. *)
Local Lemma subgraph_height_target_pullback j (phi : DY) :
  (forall y, tvY phi y = beta j y *: Omega) -> forall x,
  ev 1%N (pull (smooth_test_inclusion hEY phi)) x =
    beta j (h x) *: @normal_top_last_covector R n.
Proof.
move=> hPhi x.
rewrite (smooth_form_pullback_values
  (@SmoothFormPullback.laws R h2 N 1 1 setT Full hU hFull h
    (fun _ _ => I) hf) (x := x) _ I
  (norm_differential_linear hNX hNY (hU I) (@subgraph_height_map_bounded R n))).
change (A_m_dual (hom_as_linear h) (tvY phi (h x)) =
  beta j (h x) *: @normal_top_last_covector R n).
rewrite hPhi linearZ.
change (beta j (h x) *: A_m_dual (hom_as_linear h) Omega =
  beta j (h x) *: @normal_top_last_covector R n).
by rewrite subgraph_height_volume_pullback.
Qed.

(** Source for [subgraph_height_cutoff_on_support]: the scalar cutoff
    of 4.5.8, p. 481, can be chosen to be one on the heights of a
    compact ambient test support used in 4.5.9 (13), p. 489. *)
Local Lemma subgraph_height_cutoff_on_support (psi : D k) :
  exists j, forall x, supp k psi x -> beta j (h x) = 1.
Proof.
have [K hK] := smooth_test_support_bound (hE k) psi.
have [M [hM hB]] := @normal_top_height_bounded R n.
have hContinuous : continuous (fun x : XT => (height x : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R XT (real_line_metric R)
    _ M hM) => x y.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE -linearB.
  exact: hB.
have hCompact : compact ((fun x : XT => (height x : real_line_metric R))
    @` smooth_compact_carrier K).
  apply: continuous_compact (smooth_compact_is_compact K).
  exact: continuous_subspaceT hContinuous.
have [A hA] := @compact_real_bounded R _ hCompact.
exists (Num.truncn A) => x hx.
rewrite subgraph_height_map_value.
apply: normal_top_cutoff_inner; first exact: ltn0Sn.
apply: (le_trans _ (ltW (truncnS_gt A))).
apply: hA; exists x => //; exact: hK.
Qed.

(** Source for [subgraph_height_ambient_test_integral]: the signed
    action of the local height slices on any compact ambient test
    integrates to the actual last-coordinate contraction, the
    4.3.2(1) identity used for Federer 4.5.9 (13), p. 489. *)
Theorem subgraph_height_ambient_test_integral (T : C (k + 1))
    (hT : lflat (k + 1) T) (psi : D k) :
  is_measure_integral Leb (real_total_integrand
    (fun y => cv k (local_slice T hT y) psi))
    (cv k (contr last T) psi)%:E.
Proof.
have [j hOne] := subgraph_height_cutoff_on_support psi.
have [phi hPhi] := subgraph_height_target_cutoff_test_exists j.
have hVolume : tvY phi =
    @slice_scalar_volume_form R h2 1 (fun y : Y => beta j y).
  exact: funext hPhi.
have hI := @subgraph_local_slice_smooth_test_integral R h2 N 1 k
  setT hU h hLocal hf T hT psi (fun y : Y => beta j y) phi
  (subgraph_height_target_cutoff_baire j) hVolume.
have hAction : cv k (contr (pull (smooth_test_inclusion hEY phi)) T) psi =
    cv k (contr last T) psi.
  rewrite !current_contraction_evaluation.
  congr (cv (1 + k) (transport T) _).
  apply: (smooth_test_values_extensional (hE (1 + k))) => x _.
  pose prod a := @current_test_form_product R h2 N 1 k setT hU a psi.
  change (@current_test_value R h2 N setT hU (1 + k)
    (prod (pull (smooth_test_inclusion hEY phi))) x =
      @current_test_value R h2 N setT hU (1 + k) (prod last) x).
  rewrite /prod.
  rewrite !(@current_test_form_product_values R h2 N 1 k setT hU _ _ x I)
    (subgraph_height_target_pullback hPhi) normal_top_last_form_value.
  case: (pselect (supp k psi x)) => hx; first by rewrite hOne // scale1r.
  have hZero := @map_slice_test_value_outside R h2 N setT hU k psi x I hx.
  by rewrite hZero
    !(bil0r (@form_wedge_bilinear R h2 X R^o _ (scalar_bilinear R) 1 k)).
rewrite hAction in hI.
apply: (slice_real_total_almost_integral hLeb _ hI).
have [K hK] := smooth_test_support_bound (hE k) psi.
have [gamma [V [_ [hKV [_ hGamma]]]]] :=
  @current_compact_scalar_cutoff R h2 N setT hU K.
have hPsi : supp k psi `<=` V := subset_trans hK hKV.
have hAE := @federer_4_3_1_slice_locally_flat R h2 N 1 k setT hU
  h hLocal T hT.
apply: (measure_almost_everywhere_mono hLeb _ hAE) => y [hZ _] /=.
case: (eqVneq (beta j y) 1) => [->|hy]; first by rewrite mul1r.
have hSupp := @federer_4_3_1_slice_support R h2 N 1 setT hU
  h hLocal k _ (hT gamma) y _ (hZ gamma).
have hZero : cv k (cut k gamma (local_slice T hT y)) psi = 0.
  apply: current_test_disjoint_support_zero => x hx hXPsi.
  move/eqP: hy; apply.
  have e : h x = y := (hSupp x hx).1.
  by rewrite -e hOne.
have hPlain : cv k (local_slice T hT y) psi = 0.
  by rewrite current_contraction_evaluation
    (map_slice_cutoff_test_fix hGamma hPsi) in hZero.
by rewrite hPlain mulr0.
Qed.

(** Source for [subgraph_height_flat_volume_contraction]: for a
    compact flat localization, the 4.3.1 volume contraction is the
    actual last-coordinate contraction used in the mass identity
    of Federer 4.5.9 (13), p. 489. *)
Theorem subgraph_height_flat_volume_contraction (T : C (k + 1))
    (hT : flat (k + 1) T) :
  @map_slice_form_contraction R h2 N 1 k setT hU h hLocal T hT
    (fun _ => Omega) = contr last T.
Proof.
pose hTL := @map_slice_flat_locally_flat R h2 N setT hU (k + 1) T hT.
apply: (@current_values_extensional R h2 N k setT hU) => psi.
have hI := subgraph_height_ambient_test_integral hTL psi.
have hOne : @is_slice_bounded_baire_function R 1 (fun _ => 1).
  split; first exact: continuous_baire_function (@cst_continuous YT
    [the topologicalType of real_line_metric R] 1).
  by exists 1; split; [exact: ler01 | move=> y; rewrite normr1].
have hJ := @federer_4_3_2_1 R h2 N 1 k setT hU h hLocal
  T hT (fun _ => 1) psi hOne.
have e : @slice_scalar_volume_form R h2 1 (fun _ => 1) = fun _ => Omega.
  by apply: funext => y; rewrite /slice_scalar_volume_form scale1r.
rewrite e in hJ.
have hAE := @map_slice_exists_almost R h2 N 1 k setT hU h hLocal T hT.
pose Q := @map_slice_form_contraction R h2 N 1 k setT hU h hLocal
  T hT (fun _ => Omega).
have hJ' : is_measure_integral Leb (real_total_integrand
    (fun y => cv k (local_slice T hTL y) psi)) (cv k Q psi)%:E.
  apply: (@slice_real_total_almost_integral R Y Leb hLeb _ _ _ _ hJ).
  apply: (measure_almost_everywhere_mono hLeb _ hAE) => y hy.
  have [_ hEq] := @federer_4_3_1_slice_locally_flat_agreement R h2 N 1 k
    setT hU h hLocal T hT hTL y _ hy.
  by rewrite /= mul1r hEq.
exact: (EFin_inj (measure_integral_unique hJ' hI)).
Qed.
End SubgraphHeightSliceAmbientIntegral.
