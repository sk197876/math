(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Transport a square moment from the physical ball to the
    flattened patch with the spherical chart's unit Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNormedTopology InnerProductUP
  InnerNorm FiniteCoordinates EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasurePushforward
  MeasureIntegralUP MeasurableFunctionUP MeasurableGraphEquivalence PushforwardMeasurabilityTransfer
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartLipschitz BallBoundaryChartImage
  BoundaryChartPatchRestriction BoundarySquareRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartPullbackMoment.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation ball := [set x : E | `|x| < r].
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variable K : set E.
Hypotheses (hKM : measure_measurable Leb K) (hK : forall x, K x -> `|x| < r/2).
Local Notation P := (half `&` K).
Local Notation mu := (measure_restrict Leb P).
Local Notation nu := (measure_restrict Leb ball).
Local Notation tau := (measure_restrict Leb (chart @` P)).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Variables (H : lmodType R) (dot : H -> H -> R).
Hypothesis hDot : is_inner_product dot.
Local Notation HT := (inner_metric_space hDot).
Local Notation NH := (inner_norm hDot).
Local Notation M gamma P := (is_measure_measurable_function gamma (partial_function_total (P : E -> HT))).
Local Notation SqH P := (fun x => (NH (P x))^+2).

Theorem giusti_8_5_chart_pullback_square_moment (f : E -> HT) a :
  M nu f -> I nu (SqH f) a ->
  M mu (fun x => f (chart x)) /\
  exists b, I mu (SqH (fun x => f (chart x))) b /\ 0 <= b <= a.
Proof.
move=> hf ha.
have [hP [hU hUM]] := @giusti_8_5_localised_patch_geometry R n r hr K hKM hK.
have [hf0 [b [hb hB]]] := @giusti_10_3_square_moment_restrict R E H dot hDot Leb hLeb
  ball (chart @` P) hU hUM f a hf ha.
split.
- have e := @giusti_8_5_ball_chart_restricted_pushforward R n r hr P hP.
  have hF : M (measure_pushforward chart mu) f by rewrite e.
  have hComp := @measurable_function_pushforward_precompose R E E HT chart mu
    (partial_function_total f) (can_inj (@giusti_8_5_ball_boundary_chart_involutive R n r)) hF.
  apply: (@measurable_function_graph_equivalent R E HT mu _ _ _ hComp)=> x z.
  exact: iff_refl.
exists b; split.
- exact: (@giusti_8_5_ball_chart_change_of_variables R n r hr P (SqH f) b%:E hP).2 hb.
have h0 := @total_integral_nonnegative R E tau (SqH f) b%:E
  (measure_restrict_is_measure hLeb (chart @` P)) (fun x => sqr_ge0 (NH (f x))) hb.
by rewrite lee_fin in h0; rewrite h0 hB.
Qed.
End BoundaryChartPullbackMoment.
