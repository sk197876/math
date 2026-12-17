(** Federer (1969), 4.3.4, p. 441: integration against the differential
    of the target trapezoid. A compact scalar test agrees with the
    coordinate near the trapezoid image. The image formula 4.1.25
    computes the action on its differential. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  LinearGroupTopology
  NormDifferentialUP NormOpenDomainLaws NormDifferentialLocalAgreement
  NormRegularity NormRegularityOperations InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanScalarCoordinateMaps EuclideanCoordinateForms AlternatingForms AlternatingZero
  AlternatingPairing PairingLinear TensorUP ExteriorGrading ExteriorMaps ExteriorMapScaling
  ExteriorDerivativeUP ExteriorDerivativeZeroDegree CurrentFormInducedNorm
  CurrentSpaces CurrentCoefficientNorms CurrentTestFormProduct
  CurrentTestExteriorDerivative SmoothCurrentExteriorDerivative SmoothTestSpaces SmoothCompactSet
  CurrentBoundedNeighbourhoodTest ScalarCurrentIntervalCompact
  CurrentScalarCutoffFormTest CurrentSliceCutoff CurrentTopFlatDensity
  CurrentLipschitzLebesgueAction CurrentLipschitzLebesgueActionIntegrand
  CurrentLipschitzLebesgueActionDensity EuclideanLebesgueDimensions
  CompactSummableMultivectors CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CompactSummableFullCurrentAction
  CompactSummableAmbientFieldRepresentative CurrentFlatLipschitzPushforwardSealed
  CompactSummableFieldSealed CompactSummableFieldLaws
  LipschitzUP LipschitzBasic MetricClosedBalls FlatCurrentsUP CurrentDensityAction
  MapSliceTopAction MapSliceBallForm SubgraphHeightSliceMap
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  SliceScalarTrapezoidMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarTrapezoidAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Y := (R_n R 1).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Local Notation C d := (@current_space R h2 1 Full hFull d).
Local Notation DT d := (@current_test_space R h2 1 Full hFull d).
Local Notation ev d := (@current_test_value R h2 1 Full hFull d).
Local Notation value d := (@current_value R h2 1 Full hFull d).
Local Notation de := (@current_test_exterior_derivative R h2 1 0%N Full hFull).
Local Notation hE d := (@current_smooth_space_laws R h2 1 Full hFull d).
Local Notation Omega := (map_slice_volume_form h2 1%N).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation VN := (@current_vector_mass R h2 1 1).
Local Notation hVN := (@current_vector_mass_real_norm R h2 1 1).
Local Notation field_value :=
  (@compact_summable_field_value R YT (exterior_power Y 1) VN hVN Leb hLeb).
Local Notation hN0 := (@current_form_comass_real_norm R h2 1 0%N).
Local Notation N0 := (@current_form_comass R h2 1 0%N).

(** Source for [slice_scalar_interval_coordinate_test]: in the smoothing argument
    of 4.3.4, p. 441, the coordinate and its differential can be tested
    on the compact image of gamma_h. This supplies a compact test with
    those values on a neighbourhood of [0,1]. *)
Lemma slice_scalar_interval_coordinate_test (lower upper : R) :
  exists alpha : DT 0%N,
    (forall y, (lower <= p y <= upper)%R -> ev 0%N alpha y = @zero_form R Y R^o (p y)) /\
    (forall y, (lower < p y < upper)%R -> ev 1%N (de alpha) y = Omega).
Proof.
pose K := scalar_current_compact_interval R lower upper.
have [chi [_ [_ hChi]]] := @current_bounded_neighbourhood_test_exists R h2 1 K
  Full (@openT YT) (fun _ _ => Logic.I).
pose coord := @euclidean_scalar_coordinate_map R 1 ord0.
have hCoord k : norm_class hNY (@scalar_absolute_value_norm R) Full coord k.
  exact: (@norm_class_linear R Y R^o NY (fun a : R^o => `|a|)
    hNY (@scalar_absolute_value_norm R) Full coord k hFull
    (@euclidean_scalar_coordinate_bounded R 1 ord0)).
have [t ht] := @current_slice_smooth_scalar_realisation R h2 1 Full hFull coord hCoord.
pose alpha := @current_scalar_cutoff_form_test R h2 1 0%N Full hFull t chi.
have hA y : (lower <= p y <= upper)%R -> ev 0%N alpha y = @zero_form R Y R^o (p y).
  move=> hy.
  have hK : smooth_compact_carrier K y by rewrite /K scalar_current_compact_interval_carrier.
  rewrite /alpha current_scalar_cutoff_form_test_values // (hChi y hK) zero_formK scale1r.
  exact: ht y Logic.I.
exists alpha; split=> // y /andP [hl hu].
pose delta := Num.min (p y-lower) (upper-p y).
have hd : 0 < delta by rewrite /delta lt_min; apply/andP; split; lra.
have hNear v : NY v < delta -> (lower <= p (y+v) <= upper)%R.
  rewrite euclidean_one_norm_coordinate.
  change (`|p v| < delta -> (lower <= p (y+v) <= upper)%R).
  rewrite /delta lt_min=> /andP [hV1 hV2].
  have hSum : p (y+v) = p y+p v by rewrite /euclidean_one_project ffunE.
  have hNeg := ler_norm (-p v); rewrite normrN in hNeg.
  have hPos := ler_norm (p v).
  rewrite hSum; apply/andP; split; lra.
have [D [hD hAlt]] := @exterior_derivative_zero_degree R Y R^o NY (fun t:R^o=>`|t|)
  hNY (@scalar_absolute_value_norm R) N0
  (@current_form_comass_is_induced R h2 1 0%N) Full coord y coord
  (@euclidean_coordinate_original_differential R 1 ord0 y).
pose inc := smooth_test_inclusion (hE 0%N) alpha.
have hActual := @smooth_current_exterior_derivative_actual R h2 1 0%N Full hFull
  inc y Logic.I.
have hTransfer : @has_norm_differential R Y (A_m Y R^o 0%N) NY N0 Full
    (@current_smooth_value R h2 1 Full hFull 0%N inc) y D.
  apply: (@norm_differential_local_agreement R Y (A_m Y R^o 0%N) NY N0 hNY Full Full _ _ y D
    delta hd _ _ hD).
  - by move=> v _.
  - by move=> v hv _; rewrite -(hA _ (hNear v hv)).
have hOther : @has_exterior_derivative R Y R^o NY 0%N N0 Full
    (@current_smooth_value R h2 1 Full hFull 0%N inc) y
    (@euclidean_coordinate_form R 1 ord0).
  exists D; split; [exact: hTransfer | exact: hAlt].
rewrite subgraph_height_volume_covector.
change (@current_smooth_value R h2 1 Full hFull 1%N
  (smooth_test_inclusion (hE 1%N) (de alpha)) y = @euclidean_coordinate_form R 1 ord0).
rewrite current_test_exterior_derivative_inclusion.
exact: (@exterior_derivative_unique R Y R^o NY hNY 0%N N0 hN0 Full
  (@current_smooth_value R h2 1 Full hFull 0%N inc) y _ _ hActual hOther).
Qed.

(** Source for [slice_scalar_coordinate_test]: the coordinate
    near the range of the unit trapezoid in Federer 4.3.4, p. 441. *)
Lemma slice_scalar_coordinate_test :
  exists alpha : DT 0%N,
    (forall y, (-1 <= p y <= 2)%R -> ev 0%N alpha y = @zero_form R Y R^o (p y)) /\
    (forall y, (-1 < p y < 2)%R -> ev 1%N (de alpha) y = Omega).
Proof. exact: (@slice_scalar_interval_coordinate_test (-1) 2). Qed.

(** Source for [slice_scalar_trapezoid_action]: the trapezoid derivative
    in the display of 4.3.4, p. 441. The two endpoints are null for the
    top-dimensional density. Closed balls of radius h/2 therefore give
    the same integral as the open band. *)
Lemma slice_scalar_trapezoid_action (Q : C 1%N)
    (hQ : @is_flat_current R h2 1 1 Full hFull Q)
    a h (hh : 0 < h) (alpha : DT 0%N) :
  (forall z, (0 <= p z <= 1)%R -> ev 1%N (de alpha) z = Omega) ->
  let G := @slice_scalar_trapezoid_map R a h in
  let hG := metric_lipschitz_is_local (@slice_scalar_trapezoid_map_lipschitz R a h hh) in
  (map_slice_top_action Q (map_slice_ball_form h2 (e (a+h/2)) (h/2)) / h) =
  value 1%N (@CurrentFlatLipschitzPushforward.value R h2 1 1 1
    Full Full hFull hFull G (fun _ _ => Logic.I) hG Q hQ) (de alpha).
Proof.
move=> hAlpha G hG.
have [xi hXi] := (@current_top_flat_density R h2 1 Full hFull Q).1 hQ.
move: hQ; rewrite hXi=> hQ.
pose hFlat := @current_lipschitz_lebesgue_action_density_flat R h2 1 1 Full hFull xi.
have -> : hQ = hFlat := Prop_irrelevance _ _.
pose raw := @compact_summable_multivector_ambient_value R h2 1 1 Full hFull xi.
pose P := @compact_summable_multivector_current R h2 1 1 Full hFull xi.
pose phi := map_slice_ball_form h2 (e (a+h/2)) (h/2).
pose A := map_slice_top_action P phi.
have [f [hf _]] := @compact_summable_ambient_field_representative R h2 1 1 xi.
have hAction := @map_slice_top_action_integral R h2 1 P phi f
  (map_slice_ball_form_baire h2 _ _).
have hDensity := @compact_summable_full_current_action R h2 1 1 xi.
have hDensityF : @is_current_density_action R h2 1 1 Leb (field_value f) P.
  by rewrite hf.
have hBall := hAction hDensityF.
rewrite hf in hBall.
have hScaled := @real_total_integral_scale R YT Leb hLeb
  (fun y => pairing (raw y) (phi y)) A h^-1 hBall.
have hImage := @current_lipschitz_lebesgue_action R h2 1 1 1 xi G
  (@slice_scalar_trapezoid_map_lipschitz R a h hh) (de alpha).
pose Bad := [set y : Y | p y = a] `|` [set y : Y | p y = a+h].
have hNull : Leb Bad = 0%E.
  exact: (@measure_null_union R YT Leb hLeb _ _
    (slice_scalar_line_atom_null a) (slice_scalar_line_atom_null (a+h))).
have hGood : measure_almost_everywhere Leb (~` Bad).
  by rewrite /measure_almost_everywhere setCK.
have hEqual : measure_almost_equal Leb
    (real_total_integrand (fun y : YT => h^-1 * pairing (raw y) (phi y)))
    (@current_lipschitz_lebesgue_action_integrand R 1 1 1 G raw (ev 1%N (de alpha))).
  apply: (@measure_almost_everywhere_mono R YT Leb hLeb (~` Bad) _ _ hGood)=> y hy.
  have hA0 : p y <> a by move=> heq; apply: hy; left.
  have hB0 : p y <> a+h by move=> heq; apply: hy; right.
  have hD := @slice_scalar_trapezoid_map_differential R a h y hh hA0 hB0.
  pose c := if pselect ((a<p y<a+h)%R) then h^-1 else 0.
  exists ((h^-1 * pairing (raw y) (phi y))%:E); split.
    by apply/real_total_integrand_graph.
  apply/current_lipschitz_lebesgue_action_integrand_graph; exists (c *: (@hom_identity R Y)).
  split; first exact: hD.
  have hC v : hom_as_linear (c *: (@hom_identity R Y)) v =
      c *: (linear_id Y) v.
    by rewrite hom_as_linearE hom_scaleE hom_identityE.
  rewrite (exterior_power_map_scale hC) exterior_power_map_identity expr1
    (hAlpha _ (@slice_scalar_trapezoid_map_range R a h hh y)).
  rewrite -pairing_leftE linearZ pairing_leftE.
  have hBand : @metric_closed_ball R [the metricType R of YT] (e (a+h/2)) (h/2) y <->
      (a<p y<a+h)%R.
    rewrite slice_scalar_line_ball.
    have hEnds : a+h/2-h/2=a /\ a+h/2+h/2=a+h by split; field.
    rewrite hEnds.1 hEnds.2; split=> /andP [hl hu]; apply/andP; split.
    - rewrite lt_neqAle hl andbT; apply/eqP=> heq; exact: hA0 (esym heq).
    - rewrite lt_neqAle hu andbT; apply/eqP=> heq; exact: hB0 heq.
    - exact: ltW hl.
    - exact: ltW hu.
  rewrite /phi /map_slice_ball_form /c.
  case: (pselect (@metric_closed_ball R [the metricType R of YT] (e (a+h/2)) (h/2) y))=> hBallY;
  case: (pselect ((a<p y<a+h)%R))=> hBandY.
  - by [].
  - exact: False_rect _ (hBandY (hBand.1 hBallY)).
  - exact: False_rect _ (hBallY (hBand.2 hBandY)).
  - have hPair0 : pairing (raw y) (0 : A_m Y R^o 1%N) = 0.
      exact: (linear0 (pairing_right (raw y))).
    change ((0 *: pairing (raw y) Omega)%:E =
      (h^-1 * pairing (raw y) (0 : A_m Y R^o 1%N))%:E).
    by rewrite scale0r hPair0 mulr0.
have hI := @measure_integral_almost_equal R YT Leb hLeb _ _ _ hScaled hEqual.
have hV := EFin_inj (measure_integral_unique hI hImage).
by rewrite -hV /A /phi mulrC.
Qed.
End SliceScalarTrapezoidAction.
