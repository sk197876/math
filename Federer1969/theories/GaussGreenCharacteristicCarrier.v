(** Federer (1969), 4.5.6(1),(3), pp. 478–479. The characteristic
    boundary variation is the Hausdorff restriction to the actual
    exterior-normal points once the positive tangent calculation
    supplies unit multiplicity and those normals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion
  CurrentAmbientVariation EuclideanLebesgueDimensions
  EuclideanCharacteristicCurrent
  MetricDensities MetricDensityZero MetricDensityNumericalBounds
  MeasureUP MeasureBasic MeasureRestriction MeasureDensity MeasureAlmostUP
  MeasureAlmostBasic PartialFunctionUP HausdorffMeasure GaussGreenExteriorNormal
  GaussGreenHalfBallPhaseDensity GaussGreenMixedDensity
  GaussGreenUnitDensityCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section GaussGreenCharacteristicCarrier.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R)%R != 0%R.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R
  X NX x).
Local Notation H := (@hausdorff_measure R XT j).
Local Notation hH := (@hausdorff_measure_is_measure R XT j).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Variable A : set IT.
Hypothesis hA : measure_measurable Leb A.
Local Notation T := (@current_boundary R h2 n j Full hFull
  (@euclidean_characteristic_current R h2 n A hA)).
Hypothesis hT : @is_integration_representable_current R h2 n j Full hFull T.
Local Notation mu := (@current_ambient_variation R h2 n j T hT).
Local Notation D := [set x : XT | 0 < @upper_metric_density R XT j mu x].
Local Notation B := [set x : XT | exists u : X, @is_gauss_green_exterior_normal
  R n A x u].
Local Notation d := (@metric_density R XT j mu).
Local Notation lv := (measure_restrict Leb A).
Local Notation rv := (measure_restrict Leb (~` A)).
Local Notation dl := (@metric_density R IT n lv).
Local Notation dr := (@metric_density R IT n rv).

(** Source for [gauss_green_characteristic_carrier_from_tangents]:
    the positive-density and mixed-phase comparisons in Federer
    4.5.6(1),(3), p. 479, identify both the exact variation and
    the zero-density phase on almost every exterior complement. *)
Theorem gauss_green_characteristic_carrier_from_tangents :
  mu = measure_with_density H d ->
  measure_almost_everywhere_on H D [set x : XT | partial_function_graph d x 1 /\
    B x] ->
  mu = measure_restrict H B /\
  measure_almost_everywhere_on H (~` B) [set x : XT |
    partial_function_graph d x 0 /\ (partial_function_graph dl x 0 \/
      partial_function_graph dr x 0)].
Proof.
move=> hMu hUnit.
have [hMeasure hRadon] := @current_ambient_variation_laws R h2 n j T hT.
have hBD x : B x -> D x.
  move=> [u hN].
  have hL := @gauss_green_phase_half_density_lower_bound R j A x u hN.
  have hR := @gauss_green_phase_half_density_lower_bound R j (~` A) x (-u)%R
    (gauss_green_exterior_normal_complement hN).
  have hPos : 0 < (1/2 : R)%:E by rewrite lte_fin divr_gt0 ?ltr0n.
  exact: (@gauss_green_mixed_upper_density_positive R h2 j A hA hT x
    (lt_le_trans hPos hL) (lt_le_trans hPos hR)).
have [hEq hNull] := @gauss_green_unit_density_carrier R XT j mu hMeasure hRadon
  B hMu hUnit hBD.
split; first exact hEq.
apply: (@measure_almost_everywhere_on_implication R XT H _ _).2.
have hE : measure_almost_everywhere H (~` (~` B `&` D)).
  by rewrite /measure_almost_everywhere setCK.
apply: (@measure_almost_everywhere_mono R XT H hH _ _ _ hE)=> x hx hb.
have hNot : ~ D x := (fun h => hx (conj hb h)).
have hZero : upper_metric_density j mu x = 0.
  have h0 := (@metric_densities_nonnegative R XT j mu x hMeasure).2.
  apply/eqP; rewrite eq_le h0 andbT leNgt; apply/negP; exact hNot.
split; first exact: (@metric_density_zero_iff_upper_zero R XT j mu x hMeasure).2
  hZero.
have hML := measure_restrict_is_measure hm A.
have hMR := measure_restrict_is_measure hm (~` A).
case: (ltP 0 (@upper_metric_density R IT n lv x))=> hL.
- right; apply: (@metric_density_zero_iff_upper_zero R IT n rv x hMR).2.
  have hR := (@metric_densities_nonnegative R IT n rv x hMR).2.
  apply/eqP; rewrite eq_le hR andbT leNgt; apply/negP=> hPos.
  exact: hNot (@gauss_green_mixed_upper_density_positive R h2 j A hA hT x hL
    hPos).
left; apply: (@metric_density_zero_iff_upper_zero R IT n lv x hML).2.
by apply/eqP; rewrite eq_le hL (@metric_densities_nonnegative R IT n lv x
  hML).2.
Qed.
End GaussGreenCharacteristicCarrier.
