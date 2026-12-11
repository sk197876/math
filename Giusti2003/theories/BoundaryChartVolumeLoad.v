(** Giusti (2003), section 8.5 and (10.61). The localised
    volume load has a quadratic moment bounded by the original
    load and agrees with the pullback on the cutoff plateau. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP
  NormHigherCurveDerivativeUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic MeasurableTotalBasic LatticeL1ApproximationLaws SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral
  RestrictedTotalLone TotalScalarCutoff VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz BoundaryChartEnergyIntegral
  BoundaryPrincipalEnergy BoundarySingleCutoffLimit.
From Giusti2003 Require Import BoundaryChartLocalisedMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartVolumeLoad.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation ball := [set x : E | `|x| < r].
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Variable K : set E.
Hypotheses (hKM : measure_measurable Leb K) (hK : forall x, K x -> `|x| < r/2)
  (hStrip : small `<=` strip).
Local Notation P := (half `&` K).
Local Notation mu := (measure_restrict Leb P).
Local Notation nu := (measure_restrict Leb ball).
Local Notation lambda := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation hl := (measure_restrict_is_measure hLeb half).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation SqH F := (fun x => (NH (F x))^+2).
Local Notation SqY F := (fun x => (NY (F x))^+2).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation c := (Num.sqrt (n.+1)%:R*3 : R).
Local Notation B0 := ((n.+1)%:R*c^+2).
Variable chi : X -> R^o.
Variable J : X -> Hom X R^o.
Variable L : R.
Hypotheses (hChi : is_norm_class_one_field NX NS setT chi J)
  (hL : 0 <= L) (hChiB : forall x, `|chi x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y)
  (hOff : forall x, ~ K x -> chi x = 0 /\ J x = 0).
Local Notation U u := (fun x => u (chart x)).
Local Notation Z u := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (U u x)) (J x)).
Local Notation C u := (fun x => chi x*:U u x).
Local Notation G u F := (@giusti_10_1_cutoff_gradient R E H chi (Push F) (Z u)).


Theorem giusti_10_3_chart_localised_volume_load (g : E -> YT) a :
  M nu YT g -> I nu (SqY g) a ->
  exists b, M lambda YT (C g) /\ I lambda (SqY (C g)) b /\ 0 <= b <= a.
Proof.
move=> hg ha.
have hNu := @measure_restrict_is_measure R E Leb hLeb ball.
have hM0 : M nu HT (fun _ => 0) := @measurable_total_constant R E HT nu hNu 0.
have hI0 : I nu (SqH (fun _ => 0)) 0.
  have e0 : SqH (fun _ => 0) = fun _ : E => (0:R).
    by apply: funext=> x; rewrite inner_norm0 expr0n.
  rewrite e0; exact: real_total_zero_integral hNu.
have [hC [_ [b [q [hb [hB _]]]]]] := @giusti_10_3_chart_localised_moment
  R n k r hr K hKM hK hStrip chi J L hChi hL hChiB hJ hOff g (fun _ => 0) a 0
    hg ha hM0 hI0.
by exists b.
Qed.
End BoundaryChartVolumeLoad.
