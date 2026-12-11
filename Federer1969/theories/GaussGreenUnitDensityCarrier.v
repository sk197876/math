(** Federer (1969), 4.5.6(1),(3), pp. 478–479. The density-one
    result on the actual positive-density locus identifies the
    original measure and the exceptional exterior complement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureDensity MeasureDensityUP MeasureDensityTransfer RegularMeasureUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP SummableRealFunctionUP
  RadonMeasureUP MetricDensities MetricDensityNumericalBounds MetricDensityZero
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  RegularCharacteristicDensity
  GaussGreenReducedCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section GaussGreenUnitDensityCarrier.
Variable R : realType.
Variable X : metricType R.
Variable j : nat.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hr : is_radon_measure mu.
Local Notation H := (@hausdorff_measure R X j).
Local Notation hH := (@hausdorff_measure_is_measure R X j).
Local Notation D := [set x : X | 0 < upper_metric_density j mu x].
Local Notation d := (@metric_density R X j mu).
Variable B : set X.

(** Source for [gauss_green_unit_density_carrier]: the unit
    multiplicity step in Federer 4.5.6 identifies the original
    boundary variation with Hausdorff restriction to B and leaves
    no positive upper variation density outside B, almost everywhere. *)
Lemma gauss_green_unit_density_carrier :
  mu = measure_with_density H d ->
  measure_almost_everywhere_on H D [set x : X | partial_function_graph d x 1 /\
    B x] ->
  (forall x, B x -> D x) ->
  mu = measure_restrict H B /\ H (~` B `&` D) = 0.
Proof.
move=> hMu hUnit hBD.
pose chi := @CharacteristicFunction.value R X D.
have hChi := @CharacteristicFunction.laws R X D.
have hReg := borel_regular_is_regular hH (@hausdorff_measure_borel_regular R X
  j).
have hLaw := @measure_with_density_laws R X H d.
rewrite -hMu in hLaw.
have hBoth := (@measure_almost_everywhere_on_implication R X H _ _).1 hUnit.
have hAE : measure_almost_equal H d (real_total_integrand chi).
  apply: (@measure_almost_everywhere_mono R X H hH _ _ _ hBoth)=> x hx.
  case: (pselect (D x))=> hX.
  - exists 1; split; first exact (hx hX).1.
    apply/real_total_integrand_graph; by rewrite /chi (characteristic_on_set
      hChi hX).
  exists 0; split; last by apply/real_total_integrand_graph;
    rewrite /chi (characteristic_off_set hChi hX).
  apply: (@metric_density_zero_iff_upper_zero R X j mu x hm).2.
  have hNonnegative := (@metric_densities_nonnegative R X j mu x hm).2.
  apply/eqP; rewrite eq_le hNonnegative andbT leNgt; apply/negP; exact hX.
have hL := @measure_density_almost_equal R X H mu hH _ _ hLaw hAE.
have hR := @regular_characteristic_density R X H hH hReg D chi hChi.
have eD : mu = measure_restrict H D.
  apply: funext=> S.
  exact: (@measure_density_unique R X H (real_total_integrand chi)
    mu (measure_restrict H D) hL hR S).
have hNull : H (D `\` B) = 0.
  apply: (@measure_null_subset R X H hH _ _ _ hBoth).
  by move=> x [hx hn] hImp; exact: hn (hImp hx).2.
exact: (@gauss_green_reduced_carrier_variation R X j mu D B hm hr eD hNull hBD).
Qed.
End GaussGreenUnitDensityCarrier.
