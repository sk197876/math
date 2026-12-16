(** Menne (2010), proof of Lemma 3.15(7)(b), p. 399.
    For each sheet from Theorem 2.5(1), the ordinary derivative
    of its ambient graph chart gives the tangent of the varifold
    weight almost everywhere on the base of that sheet. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom NormDifferentialUP MetricSubsetBackground MetricDensities
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanParametrizedDensityTangent
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP LipschitzUP MetricBiLipschitzUP NullLipschitzArea
  MeasureSetDensity CenteredBallRelations PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardRectifiableVarifolds AllardLocalIntegralCarrierTangent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartTangent.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation IN := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space IN).
Local Notation E := (R_n R (n+m)).
Local Notation F := (R_n R n).
Local Notation G := (projection_grassmann R (n+m) n).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation HK := (@hausdorff_measure R X n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation tangent := (@approximate_tangent_plane R (n+m) n).
Variables (U : set X) (V : set (@metric_subset R GB
  (@grassmann_bundle_point R (n+m) n @^-1` U)) -> \bar R).
Local Notation mu := (local_varifold_weight V).
Variables (A : set Y) (chart : Y -> X) (p : X -> Y) (lambda : R).
Local Notation B := (chart @` A).
Local Notation density :=
  (measure_set_density Leb (@centered_closed_ball_relation R [the metricType R of Y])).

(** Source for [menne_3_15_chart_tangent]: Menne (2010), 3.15(7)(b),
    p. 399. Federer 3.2.17 identifies the tangent of the sheet
    measure with the range of its derivative. Allard 3.5(1)(b)
    identifies that tangent with the one of the local varifold. *)
Theorem menne_3_15_chart_tangent (D : Y -> Hom F E) :
  open U -> is_local_integral_varifold V -> measure_measurable HK B ->
  B `<=` U -> (forall x, B x -> (0 < upper_metric_density n mu x)%E) ->
  is_metric_bilipschitz_bound A chart lambda -> 1 < lambda ->
  is_metric_lipschitz_bound setT p 1 -> (forall y, A y -> p (chart y) = y) ->
  measure_almost_everywhere_on Leb A [set y |
    injective (D y) /\
    has_norm_differential (inner_norm IN) (inner_norm IP) setT chart y (D y) /\
    partial_function_graph (density (~` A)) y 0%E] ->
  measure_almost_everywhere_on Leb A [set y |
    exists S : G, partial_function_graph (tangent mu) (chart y) S /\
      range (set_val S : Hom E E) = range (D y)].
Proof.
move=> open_U integral_V meas_B B_U positive_B bilip lambda1 lip_p inverse_p ordinary.
pose sheet := measure_restrict HK B.
pose agrees := partial_function_agreement (tangent mu) (tangent sheet).
have null_bad : HK (B `\` agrees) = 0%E.
  exact: (@allard_local_integral_carrier_tangent R (n+m) n U V B
    open_U integral_V meas_B B_U positive_B).
have null_projected : Leb (p @` (B `\` agrees)) = 0%E.
  rewrite -(euclidean_hausdorff_spherical_lebesgue _).1.
  exact: (null_hausdorff_lipschitz_image lip_p null_bad).
have measure_L := @euclidean_lebesgue_is_measure R n.
have transfer : measure_almost_everywhere_on Leb A [set y | agrees (chart y)].
  apply: (measure_null_subset measure_L _ null_projected)=> y [Ay fails].
  exists (chart y); last exact: inverse_p y Ay.
  by split=> //; exists y.
have ordinary_ae := (measure_almost_everywhere_on_implication _ _ _).1 ordinary.
have transfer_ae := (measure_almost_everywhere_on_implication _ _ _).1 transfer.
have both := measure_almost_everywhere_and measure_L ordinary_ae transfer_ae.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono measure_L _ both)=> y [at_y at_sheet] Ay.
have [injective_D [derivative full_density]] := at_y Ay.
have [S [graph_mu graph_sheet]] := at_sheet Ay.
have [_ [_ [_ [tangentE [rangeE _]]]]] :=
  @federer_3_2_17 R n (n+m) A chart lambda y (D y)
    bilip lambda1 Ay injective_D derivative full_density.
have cone_S := (approximate_tangent_planeE _ _ _).1 graph_sheet.
exists S; split=> //.
have planeE : range (set_val S : Hom E E) = [set v | exists w, (set_val S : Hom E E) w = v].
  by apply/seteqP; split=> [v [w _ <-]|v [w <-]]; exists w.
by rewrite planeE -cone_S tangentE rangeE.
Qed.

End ChartTangent.
