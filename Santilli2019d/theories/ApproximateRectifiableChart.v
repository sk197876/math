(** Santilli (2019), Remark 3.16, pp. 1030–1031. At Hausdorff
    almost every point of a finite rectifiable set, retain a
    full-density chart and its tangent from Federer 3.2.17–19.
    The chart gives the directional lower mass after centring. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP Hom EuclideanLebesgueDimensions CenteredBallRelations
  MetricClosedBalls CoveringFamilyUP MetricBiLipschitzUP LipschitzUP PartialFunctionUP MeasureSetDensity
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostOnCover
  RectifiableSetUP RectifiableCompactChartsUP RectifiableCompactCharts RectifiableCompactChartLaws
  RectifiableChartRegularParameters EuclideanParametrizedDensityTangent
  EuclideanLinearRangePlane MeasureApproximateTangentUP NormDifferentialUP NormClassOneNormalization
  ModuleQuotient GrassmannSubspaces.
From Santilli2019d Require Import ApproximateChartDirectional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateRectifiableChart.
Variables (R : realType) (m n : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation H := (@hausdorff_measure R (X n) m).
Variable A : set (X n).
Local Notation A0 a := ((fun x : X n => x-a) @` A).
Local Notation B := (@metric_open_ball R (X n)).

Definition santilli_3_16_rectifiable_chart_at (a : X n) : Prop :=
  exists (E0 : set (X n)) (P : GrassmannSubspaces.G (E n) m),
    E0 `<=` A /\
    measure_approximate_tangent_cone (hN n) (measure_restrict H E0) m a = [set v | grassmann_val P v] /\
    forall v, grassmann_val P v -> forall e, 0 < e -> exists delta c : R, 0 < delta /\ 0 < c /\
      forall r, 0 < r <= delta ->
        ((c*r^+m)%:E <= H (A0 a `&` B (r*:v) (e*r)))%E.

Theorem santilli_3_16_ae_rectifiable_chart :
  is_measure_m_rectifiable H m A -> measure_measurable H A ->
  measure_almost_everywhere_on H A santilli_3_16_rectifiable_chart_at.
Proof.
move=> rect_A measurable_A.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have two : 1 < (2:R) by rewrite ltr1n.
have two0 : 0 < (2:R) := ltr0n R 2.
have [K [f charts]] := @federer_3_2_18 R m n 2 A rect_A measurable_A two.
have constant : @is_metric_lipschitz R (X n) (X 0) setT (fun _ => 0).
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  by move=> x y _ _; rewrite mdistxx mul1r mdist_ge0.
have covered j : measure_almost_everywhere_on H (f j @` K j) santilli_3_16_rectifiable_chart_at.
  have [chart image] := charts.1 j.
  have [F [sub_F [loss regular]]] := @rectifiable_chart_regular_parameters R m n 0 2 (K j) (f j)
    (fun _ => 0) two0 chart constant.
  apply: (measure_null_subset measure_H _ loss)=> z [on_chart no_data].
  split; first exact on_chart.
  move=> [x Fx eq].
  apply: no_data; rewrite -eq.
  have [density [[D [diff injectD]] _]] := regular x Fx.
  have bilip := uniform_compact_chart_bilipschitz chart.
  have ordinary := @federer_3_2_17 R m n (K j) (f j) 2 x D bilip two (sub_F x Fx) injectD diff density.
  have [P plane] := @euclidean_injective_range_plane R m n D injectD.
  exists (f j @` K j),P; split; first exact image.
  split; first by rewrite ordinary.2.2.2.1 ordinary.2.2.2.2.1 plane.
  move=> v Pv e e0.
  have range_v : range D v by rewrite plane.
  have [h _ hv] := range_v.
  pose g : X m -> X n := fun y => f j y-f j x.
  have dist_same y w : mdist (g y) (g w) = @mdist R (X n) (f j y) (f j w).
    by rewrite !inner_metric_distanceE /g opprB addrA subrK.
  have bi_g : @is_metric_bilipschitz_bound R (X m) (X n) (K j) g 2.
    split.
    - split; first exact bilip.1.1.
      by move=> y w Ky Kw; rewrite dist_same; exact: bilip.1.2 y w Ky Kw.
    by move=> y w Ky Kw; rewrite dist_same; exact: bilip.2 y w Ky Kw.
  have image_g : g @` K j `<=` A0 (f j x).
    move=> y [w Kw <-]; exists (f j w); last reflexivity.
    by apply: image; exists w.
  have diff_g : has_norm_differential (N m) (N n) setT g x D.
    have translated := @norm_differential_translate R (E m) (E n) (N m) (N n)
      setT (f j) 0 x (f j x) D (ltac:(by rewrite add0r)).
    by move: translated; rewrite (_ : (fun y : E m => f j (0+y)-f j x)=g); last by apply: funext=> y; rewrite add0r.
  have [delta [c [delta0 [c0 lower]]]] := @santilli_3_16_chart_direction_lower_mass R m n
    (K j) (A0 (f j x)) x h g D 2 two0 bi_g image_g diff_g density e e0.
  exists delta,c; split; first exact delta0.
  split; first exact c0.
  by move=> r near; move: (lower r near); rewrite /g subrr add0r hv.
apply: (@measure_almost_on_countable_cover R (X n) nat H A setT (fun j => f j @` K j) _
  measure_H (countableP _) charts.2.2).
by move=> j _; exact: covered j.
Qed.

End ApproximateRectifiableChart.
