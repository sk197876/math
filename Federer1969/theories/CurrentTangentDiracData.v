(** Federer (1969), 4.3.17(1), p. 457. A nonzero real multiple
    of the point current has the actual signed and metric data
    appearing in the tangent formula at its atom. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import
  Bilinear GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness ExteriorGrading AlternatingPairing PairingLinear
  CurrentSpaces CurrentDomain CurrentDirac CurrentDiracDensity
  CurrentDiracRadonRepresentation CurrentDiracOrientation CurrentEvaluation
  CurrentSupportGeometry CurrentSupportExtensionality
  CurrentIntegrationCriterion CurrentDensityAction
  CurrentScaledVariationAndOrientation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentOrientationSealed
  CurrentOrientationAlmost NormalisedCurrentSealed EuclideanFullDomainMeasure
  PointMassMeasure PointMassIntegral HausdorffMeasure HausdorffCountingMeasure
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MetricDensities
  MeasureScaleIntegral MeasurePushforward MeasureRestriction PartialFunctionUP
  PositiveRadiusLimitCongruence
  SummableRealFunctionUP CurrentTangentStatement CurrentTangentLocalFlat
  CurrentTangentRescaling CurrentTangentGermLimit CurrentTangentDirac
  CurrentPointEvaluation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDiracData.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT 0%N).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation V := (exterior_power X 0%N).
Local Notation unit := (@current_scalar_multivector_unit R n).
Local Notation delta := (@dirac_current R h2 n Full hFull).
Variables (b : X) (c : R).
Local Notation bU := (@euclidean_full_domain_point R n b).
Local Notation D := (c *: delta b).
Local Notation hD := (@current_dirac_representable R h2 n Full hFull b Logic.I).
Hypothesis hT : @is_integration_representable_current R h2 n 0%N Full hFull D.
Local Notation mu := (@NormalisedCurrent.measure R h2 n 0%N Full hFull D hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n 0%N Full
  hFull D hT).
Local Notation O := (@CurrentOrientation.value R h2 n 0%N Full hFull D hT).
Local Notation Gamma := (@CurrentOpenAmbientVariation.value
  R h2 n 0%N Full hFull D hT).

(** Source for [current_tangent_scaled_dirac_subtype_variation]:
    The degree-zero case of 4.3.17(1), p. 457, uses the signed point current
    whose variation is its absolute weight at the point. *)
Lemma current_tangent_scaled_dirac_subtype_variation :
  mu = measure_scale `|c| (point_mass R bU).
Proof.
rewrite (@current_scaled_variation R h2 n 0%N Full hFull (delta b) hD c hT)
  (@current_dirac_variation R h2 n Full hFull b Logic.I hD).
reflexivity.
Qed.

(** Source for [current_tangent_scaled_dirac_variation]:
    The ambient variation in the degree-zero case of 4.3.17(1), p. 457, is
    the absolute point weight times the Dirac measure. *)
Lemma current_tangent_scaled_dirac_variation :
  Gamma = measure_scale `|c| (point_mass R (b : XT)).
Proof.
rewrite current_open_ambient_variation_actual
  current_tangent_scaled_dirac_subtype_variation.
apply: funext=> A.
by rewrite /measure_pushforward /measure_scale /point_mass.
Qed.

(** Source for [current_tangent_scaled_dirac_upper_density]: the
    point variation in Federer 4.3.17(1), p. 457, has absolute
    point weight as its upper density, including the zero weight. *)
Lemma current_tangent_scaled_dirac_upper_density :
  @upper_metric_density R XT 0%N Gamma b = `|c|%:E.
Proof.
rewrite current_tangent_scaled_dirac_variation.
case: (eqVneq c 0)=> [hc|hc].
- rewrite hc normr0 /upper_metric_density.
  have e : @metric_ball_density R XT 0%N
      (measure_scale 0 (point_mass R (b : XT))) b = (fun _ : R => 0%E).
    by apply: funext=> r; rewrite metric_ball_density_zero_degree
      /measure_scale mul0e.
  by rewrite e (@positive_radius_limits_constant R 0%E).1.
have hd : 0 < `|c| by rewrite normr_gt0.
exact: (@current_tangent_positive_atom R n b `|c| hd).1.1.
Qed.

(** Source for [current_tangent_scaled_dirac_orientation]:
    The orienting vector of the degree-zero current in 4.3.17(1), p. 457, is
    the sign of its nonzero weight. *)
Lemma current_tangent_scaled_dirac_orientation : c != 0 ->
  exists v : V, `|c| *: v = c *: unit /\ partial_function_graph O bU v.
Proof.
move=> hc.
have hd : 0 < `|c| by rewrite normr_gt0.
have eAux := @current_dirac_auxiliary_at_point R h2 n Full hFull b Logic.I hD.
have hGraph := @current_orientation_normalised_agreement R h2 n 0%N Full hFull
  D hT.
have hPt (P : set UT) : measure_almost_everywhere mu P -> P bU.
  rewrite current_tangent_scaled_dirac_subtype_variation.
  move=> hP; apply: contrapT => hNo.
  move: hP; rewrite /measure_almost_everywhere /measure_scale
    (@point_mass_in R UT bU _ hNo) mule1 => hBad.
  by move: hd; rewrite -lte_fin hBad ltxx.
have hAt := hPt _ hGraph.
change (partial_function_graph O bU (xi bU)) in hAt.
case: (ltgtP c 0)=> [hNeg|hPos|hZ]; last by rewrite hZ eqxx in hc.
- have hAux := @current_scaled_negative_orientation R h2 n 0%N Full hFull
    (delta b) hD c hT hNeg.
  have he := hPt _ hAux.
  exists (-unit); split.
  - by rewrite (ltr0_norm hNeg) scalerN scaleNr opprK.
  by move: hAt; rewrite he eAux.
have hAux := @current_scaled_positive_orientation R h2 n 0%N Full hFull
  (delta b) hD c hT hPos.
have he := hPt _ hAux.
exists unit; split; first by rewrite (ger0_norm (ltW hPos)).
by move: hAt; rewrite he eAux.
Qed.

(** Source for [current_tangent_scaled_dirac_limit]:
    The actual zero-degree tangent formula on a single atom. This supports
    Federer 4.3.17(1), pp. 457–458. *)
Theorem current_tangent_scaled_dirac_limit : c != 0 ->
  @current_has_original_tangent_limit R h2 n 0%N D hT b.
Proof.
move=> hc.
have hd : 0 < `|c| by rewrite normr_gt0.
have [v [hv hV]] := current_tangent_scaled_dirac_orientation hc.
have [hDensity hCone] := @current_tangent_positive_atom R n b `|c| hd.
exists `|c|,v,(c *: delta 0); split; first exact hd.
split; first by rewrite current_tangent_scaled_dirac_variation.
split; first exact hV.
split.
- rewrite current_tangent_scaled_dirac_variation hCone hv.
  have e : measure_restrict H [set 0] = @point_mass R IT 0.
    apply: funext=> A; rewrite /measure_restrict.
    case: (pselect (A 0))=> hA.
    - have eA : [set 0] `&` A = [set 0].
        apply/seteqP; split=> x; first by move=> [hx _].
        by move=> ->; split.
      by rewrite (point_mass_in R hA) eA hausdorff_zero_singleton.
    have eA : [set 0] `&` A = set0.
      apply/seteqP; split=> x; last by move=> [].
      by move=> [-> hx]; apply: hA.
    by rewrite (point_mass_out R hA) eA
      (measure_empty (@hausdorff_measure_is_measure R IT 0%N)).
  rewrite e=> phi.
  have hI := @point_mass_real_integral R IT 0 (fun x =>
    pairing (c *: unit) (@current_test_value R h2 n Full hFull 0%N phi x)).
  rewrite (bilZl (@pairing_bilinear R X R^o 0%N))
    current_scalar_multivector_unit_pairing -dirac_current_evaluation in hI.
  by rewrite current_value_scale.
apply: (@current_tangent_rescale_germ_limit R h2 n 0%N D D (c *: delta 0) b).
- rewrite subrr.
  exact: ((@current_empty_support_iff_zero R h2 n 0%N Full hFull 0).2 erefl b).
move=> r hr; exact: (@current_tangent_rescale_dirac R h2 n b r hr c).
Qed.
End CurrentTangentDiracData.
