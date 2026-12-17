(** Federer (1969), 4.3.3, p. 440: the slice of a top-degree
    Lebesgue current by the identity is the density times the point
    current at each Lebesgue point of the original scalar density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricScaleContinuity
  NormDifferentialUP NormOpenDomainLaws NormClassZeroTopology NormCompactFunctionBound
  NormRegularity InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingZero
  AlternatingPairing AlternatingProduct ScalarCoefficients PairingLinear ZeroFormScalarProduct
  CurrentCoefficientNorms CurrentZeroCovectorMaps CurrentSpaces
  CurrentPointEvaluation CurrentDiracDensity CurrentContraction CurrentTestFormProduct
  CurrentDensityAction FlatCurrentsUP CurrentFlatIdentityPushforward
  CurrentFlatLipschitzPushforwardSealed SmoothCompactSet
  SmoothFunctionSupport SmoothTestSpaces SmoothTestEvaluation
  SmoothCompactZeroExtension MapSliceTestDense LipschitzUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanBallVolume RealMetricBackground MetricClosedBalls CenteredBallRelations BaireFunctions
  ContinuousDerivativeMeasurable MeasureLebesgueSet MeasureUP MeasureSubsetIntegral
  MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP CompactSummableFieldSealed CompactSummableFieldLaws
  MapSliceTopAction MapSliceBallForm MapSliceImage MapSliceDefinition.
From Federer Require Import SliceTopWeightedMean SliceTopWeightedField.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTopIdentity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation ident := (fun x : X => x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation DT d := (@current_test_space R h2 n Full hFull d).
Local Notation tv d := (@current_test_value R h2 n Full hFull d).
Local Notation val d := (@current_value R h2 n Full hFull d).
Local Notation hE d := (@current_smooth_space_laws R h2 n Full hFull d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation meas := (@euclidean_lebesgue_measure R n).
Local Notation hMeas := (euclidean_lebesgue_is_measure R n).
Local Notation N d := (@current_form_comass R h2 n d).
Local Notation hN d := (@current_form_comass_real_norm R h2 n d).
Local Notation V := (exterior_power X n).
Local Notation NV := (@current_vector_mass R h2 n n).
Local Notation hNV := (@current_vector_mass_real_norm R h2 n n).
Local Notation W := (@CompactSummableField.space R XT V NV hNV meas hMeas).
Local Notation fv := (@compact_summable_field_value R XT V NV hNV meas hMeas).
Local Notation Omega := (map_slice_volume_form h2 n).
Local Notation density f T := (@is_current_density_action R h2 n n meas (fv f) T).

(** Source for [slice_top_test_coefficient_data]: the scalar degree-zero
    test in the calculation of Federer 4.3.3, p. 440, is bounded,
    Lebesgue measurable and continuous at the slice point. *)
Local Lemma slice_top_test_coefficient_data (psi : DT 0) :
  let w := fun x => zero_form_value (tv 0 psi x) in
  exists M : R, 0 <= M /\ (forall x, `|w x| <= M) /\
  is_measure_measurable_function meas
    (partial_function_total (fun x : XT => (w x : real_line_metric R))) /\
  (forall (y : XI) (e : R), 0 < e -> exists d : R, 0 < d /\
    forall r (z : XI), 0 < r -> r < d -> metric_closed_ball y r z ->
      `|w z - w y| <= e).
Proof.
move=> w.
have [K hK] := smooth_test_support_bound (hE 0) psi.
have hOff x : ~smooth_compact_carrier K x -> tv 0 psi x = 0.
  exact: ((smooth_function_compact_support_iff (hE 0) K (inc 0 psi)).1 hK x).
have hGlobal := smooth_compact_zero_extension_regular (hE 0) hK.
have hClass := norm_class_continuous (hGlobal 0%N).
have [M [hM hB]] := @norm_class_zero_compact_bounded R X [the lmodType R of A_m X R^o 0]
  NX (N 0) hNX (hN 0) setT _ (tv 0 psi) (smooth_compact_is_compact K)
  (fun _ _ => Logic.I) hClass.
have hWeight x : `|w x| = N 0 (tv 0 psi x).
  exact: esym (@current_zero_form_coefficient_norm R h2 n (tv 0 psi x)).
have hC : continuous (w : XT -> real_line_metric R).
  have hCoeff : continuous (fun p : real_norm_metric_space (hN 0) =>
      (@current_zero_form_coefficient R n p : real_line_metric R)).
    apply: (@metric_fixed_lipschitz_continuous R _ _ _ 1); first exact: ler01.
    move=> a b.
    have hSub : @current_zero_form_coefficient R n (a - b) =
        @current_zero_form_coefficient R n a - @current_zero_form_coefficient R n b.
      exact: (linearB (hom_as_linear (@current_zero_form_coefficient R n)) a b).
    by rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r
      (@current_zero_form_coefficient_norm R h2 n) hSub.
  move=> x.
  change ({for x, continuous
    ((fun p : real_norm_metric_space (hN 0) =>
        (@current_zero_form_coefficient R n p : real_line_metric R)) \o
     (fun z : XT => (tv 0 psi z : real_norm_metric_space (hN 0))))}).
  apply: continuous_comp.
    exact: (@map_slice_test_value_continuous R h2 n Full hFull 0 psi x).
  exact: (hCoeff (tv 0 psi x)).
have hCI : continuous (w : XI -> real_line_metric R).
  move=> x.
  change ({for x, continuous ((w : XT -> real_line_metric R) \o
    (fun z : XI => (z : XT)))}).
  apply: continuous_comp; first exact: (@euclidean_distribution_inner_to_norm R n x).
  exact: hC x.
exists M; split; first exact: ltW hM.
split.
  move=> x; rewrite hWeight.
  case: (pselect (smooth_compact_carrier K x))=> hx; first exact: hB x hx.
  by rewrite (hOff x hx) (real_seminorm_zero (hN 0).1); exact: ltW hM.
split.
  exact: (@continuous_map_measure_measurable R [the topologicalType of XI]
    [the topologicalType of real_line_metric R] meas w
    hMeas (euclidean_lebesgue_borel_regular R n) hCI).
move=> y e he.
have hNbh : nbhs (w y : real_line_metric R)
    [set v | mdist (w y : real_line_metric R) v < e].
  apply: (proj2 (@metricType_numDomainType.nbhs_mdistP R
    [the metricType R of real_line_metric R] (w y) _)).
  by exists e.
have [d hd hD] := proj1 (metricType_numDomainType.nbhs_mdistP y _)
  (hCI y _ hNbh).
exists d; split=> // r z _ hrd hz.
have hsz : mdist y z < d := le_lt_trans hz hrd.
have hdist : mdist (w y : real_line_metric R) (w z : real_line_metric R) < e :=
  hD z hsz.
move: hdist; rewrite real_line_metric_distanceE (distrC (w y) (w z)).
exact: ltW.
Qed.

(** Source for [slice_top_identity_image_density]: the test-current
    contraction in the definition of the inclusion slice of
    Federer 4.3.3, p. 440, multiplies the original density by the
    scalar test coefficient. The pushforward by the identity fixes it. *)
Local Lemma slice_top_identity_image_density
    (hId : @is_locally_metric_lipschitz R XT XT Full ident)
    (P : C n) (hP : @is_flat_current R h2 n n Full hFull P)
    (f g : W) (psi : DT 0) :
  density f P ->
  (forall x, fv g x = zero_form_value (tv 0 psi x) *: fv f x) ->
  density g (@map_slice_image R h2 n n 0 Full hFull ident hId P hP psi).
Proof.
move=> hDensity hg phi.
(* The current contraction of Federer 4.1.7, pp. 355–356. *)
rewrite /map_slice_image current_flat_lipschitz_identity_pushforward
  current_contraction_evaluation.
pose eval := @current_test_form_product R h2 n 0 n Full hFull (inc 0 psi) phi.
have hA := hDensity eval.
have hEval x : tv n eval x =
    form_wedge h2 (@scalar_bilinear R) (tv 0 psi x) (tv n phi x).
  exact: (@current_test_form_product_values R h2 n 0 n Full hFull
    (inc 0 psi) phi x Logic.I).
have hF : (fun x => pairing (fv g x) (tv n phi x)) =
    (fun x => pairing (fv f x) (tv n eval x)).
  apply: funext=> x; rewrite hg hEval.
  rewrite -{2}(zero_form_valueK (tv 0 psi x)) original_zero_form_wedge_scalar.
  pose a := tv n phi x.
  pose v := fv f x.
  pose c := zero_form_value (tv 0 psi x).
  by rewrite -(pairing_leftE a (c *: v)) -(pairing_rightE v (c *: a))
    !linearZ pairing_leftE pairing_rightE.
by rewrite hF.
Qed.

(** Source for [slice_top_identity_at]: Federer 4.3.3, p. 440,
    for the ambient identity. At each Lebesgue point of the
    scalar volume coefficient, the actual slice limit has the
    point current as its value, multiplied by that coefficient. *)
Lemma slice_top_identity_at
    (hId : @is_locally_metric_lipschitz R XT XT Full ident)
    (P : C n) (hP : @is_flat_current R h2 n n Full hFull P) (f : W) (y : XI) :
  let q := fun x => pairing (fv f x) Omega in
  density f P ->
  measure_lebesgue_set meas (@centered_closed_ball_relation R
    [the metricType R of XI])
    (partial_function_total (fun x : XI => (q x : real_line_metric R))) y ->
  @is_map_slice_at R h2 n n 0 Full hFull ident hId P hP y
    (q y *: @full_dirac_current R h2 n y).
Proof.
move=> q hDensity hy psi.
have [M [hM [hW [hWMeas hOsc]]]] := slice_top_test_coefficient_data psi.
have [g hg] := @slice_top_weighted_field R h2 n
  (fun x => zero_form_value (tv 0 psi x)) M f hM hW hWMeas.
have hImage := @slice_top_identity_image_density hId P hP f g psi hDensity hg.
pose Q := @map_slice_image R h2 n n 0 Full hFull ident hId P hP psi.
pose J r := @map_slice_top_action R h2 n Q (map_slice_ball_form h2 y r).
have hBall r : 0 < r -> is_measure_subset_integral meas
    (@metric_closed_ball R [the metricType R of XI] y r)
    (real_total_integrand (fun z => q z * zero_form_value (tv 0 psi z)))
    (J r)%:E.
  move=> _.
  have hJ := @map_slice_ball_subset_integral R h2 n Q g y r hImage.
  have hPair : (fun z => pairing (fv g z) Omega) =
      (fun z => q z * zero_form_value (tv 0 psi z)).
    apply: funext=> z; rewrite hg /q.
    pose c := zero_form_value (tv 0 psi z).
    pose v := fv f z.
    change (pairing (c *: v) Omega = pairing v Omega * c).
    rewrite -(pairing_leftE Omega (c *: v)) linearZ pairing_leftE.
    exact: mulrC.
  by rewrite hPair in hJ.
have hq : is_measure_summable meas (real_total_integrand q).
  have hConst : is_map_slice_bounded_baire_form h2 (fun _ : X => Omega).
    split.
      apply: continuous_baire_function=> z; exact: cst_continuous.
    exists 1; split; first exact: ler01.
    by move=> z; exact: map_slice_volume_form_comass h2 n.
  have [a [ha _]] := @map_slice_density_pairing_integral R h2 n f
    (fun _ : X => Omega) 1 hConst.1 ler01
    (fun _ => map_slice_volume_form_comass h2 n).
  by exists a.
have hLim := @slice_top_weighted_mean_at R n q
  (fun x => zero_form_value (tv 0 psi x)) y M J hq hM hW (hOsc y) hy hBall.
rewrite current_value_scale full_dirac_current_evaluation.
(* The defining ball quotient of Federer 4.3.1, p. 437. *)
have hE r : val 0 (@map_slice_ball_quotient R h2 n n 0 Full hFull
    ident hId P hP y r) psi = (euclidean_unit_ball_volume R n * r ^+ n)^-1 * J r.
  by rewrite map_slice_ball_quotient_value /map_slice_functional /J /Q muln0 expr0 mul1r.
rewrite (funext hE).
exact: hLim.
Qed.
End SliceTopIdentity.
