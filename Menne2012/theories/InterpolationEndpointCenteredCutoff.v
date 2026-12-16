(** Menne (2012), proof of Lemma 6.1 at zeta = 1.
    Truncate the absolute deviation from the averaging constant.
    The truncation vanishes on the lower level and its weak
    gradient has length bounded by the original gradient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  FiniteCoordinates MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalScalarPairing TotalLoneSummability FiniteMeasureBoundedNorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevPositivePart.
From Menne2012 Require Import InterpolationWeakConvex InterpolationWeakInterior.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointCenteredCutoff.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U : set X) (u : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation L := (total_scalar_lp mu (1:R)%:E).
Local Notation W w x := ([ffun j : 'I_m => w j x] : X).
Local Notation weak u wi j := (@has_weak_derivative R m (U : set Y) interior_U 1%N
  (gt_one_coordinate_multiindex j) u wi).

Theorem menne_6_1_centered_cutoff (volume h d M : R) :
  mu setT=volume%:E -> L u -> (forall x, `|u x| <= M) -> 0 <= d ->
  (forall j, weak u (w j) j) ->
  let v := fun x => Num.max (`|u x-h| - d) 0 in
  let A := [set x | `|u x-h| <= d] in
  exists dv : 'I_m -> X -> R,
    L v /\ (forall x, 0 <= v x <= M + `|h|) /\ (forall x, A x -> v x=0) /\
    (forall x, NX (W dv x) <= NX (W w x)) /\ (forall j, weak v (dv j) j) /\
    (forall b, measure_measurable mu [set x | b < v x]).
Proof.
move=> mass Lu bounded d0 has_weak v A.
pose a x := u x-h.
pose b x := `|a x|.
pose db j x := if 0 < a x then w j x else if a x < 0 then -w j x else 0.
pose dv j x := if 0 < b x-d then db j x else 0.
have const c : L (fun _ : X => c).
  have hI := @finite_measure_constant_integral R X mu measure_mu volume c mass.
  have I : is_measure_integral mu (real_total_integrand (fun _ : X => c)) (c*volume)%:E.
    by apply: (measure_integral_graph_equivalent _ hI)=> x z; rewrite real_total_integrand_graph.
  by apply: (@summable_real_total_lone R X mu measure_mu); exists (c*volume).
have La : L a := @total_scalar_lp_subtract R X mu measure_mu (1:R)%:E u _ Lu (const h).
have Lb : L b.
  apply: (@summable_real_total_lone R X mu measure_mu).
  by exists (finite_total_scalar_lp_norm mu (1:R)%:E a);
    exact: (@total_scalar_lone_absolute_integral R X mu measure_mu a La).
have Lv : L v.
  apply: (@total_scalar_lp_positive_part R X mu measure_mu (1:R)%:E).
  exact: (@total_scalar_lp_subtract R X mu measure_mu (1:R)%:E b _ Lb (const d)).
have weak_a j : weak a (w j) j.
  have hD := @gt_7_6_weak_derivative_affine R m (U : set Y) interior_U 1 (-h) u (w j) j (has_weak j).
  have aa : (fun x : X => 1*u x + -h) = a by apply: funext=> x; rewrite /a mul1r.
  have ww : (fun x : X => 1*w j x) = w j by apply: funext=> x; rewrite mul1r.
  by rewrite aa ww in hD.
have weak_b j : weak b (db j) j := @gt_7_6_absolute_value R m (U : set Y) interior_U a (w j) j (weak_a j).
have weak_d j : weak (fun x => b x-d) (db j) j.
  have hD := @gt_7_6_weak_derivative_affine R m (U : set Y) interior_U 1 (-d) b (db j) j (weak_b j).
  have aa : (fun x : X => 1*b x + -d) = (fun x => b x-d) by apply: funext=> x; rewrite mul1r.
  have ww : (fun x : X => 1*db j x) = db j by apply: funext=> x; rewrite mul1r.
  by rewrite aa ww in hD.
exists dv; split; first exact Lv.
split.
- move=> x; apply/andP; split; first by rewrite /v le_max lexx orbT.
  have cap : b x <= M + `|h|.
    by apply: le_trans (ler_normD (u x) (-h)) _; rewrite normrN lerD2r.
  have cap0 : 0 <= M + `|h| := le_trans (normr_ge0 _) cap.
  rewrite /v ge_max cap0 andbT.
  apply: le_trans _ cap.
  have nonpos : -d <= 0 by rewrite oppr_le0.
  by have := lerD (lexx (b x)) nonpos; rewrite addr0.
split; first by move=> x hx; rewrite /v max_r // subr_le0.
split.
- move=> x.
  case: (boolP (0 < b x-d))=> hx.
  + case: (boolP (0 < a x))=> ha.
    * have E : W dv x = W w x by apply/ffunP=> j; rewrite !ffunE /dv /db hx ha.
      by rewrite E.
    case: (boolP (a x < 0))=> ha'.
    * have E : W dv x = -(W w x) by apply/ffunP=> j; rewrite !ffunE /dv /db hx (negbTE ha) ha' ?ffunE.
      by rewrite E inner_normN.
    have E : W dv x = 0 by apply/ffunP=> j; rewrite !ffunE /dv /db hx (negbTE ha) (negbTE ha') ?ffunE.
    by rewrite E inner_norm0; exact: inner_norm_nonnegative.
  have E : W dv x = 0 by apply/ffunP=> j; rewrite !ffunE /dv (negbTE hx) ?ffunE.
  by rewrite E inner_norm0; exact: inner_norm_nonnegative.
split.
- move=> j; exact: (@gt_7_6_positive_part R m (U : set Y) interior_U _ _ j (weak_d j)).
move=> t.
case: (ltP t 0)=> sign.
- have full : [set x | t < v x] = setT.
    apply/seteqP; split=> x // _.
    change (is_true (t < Num.max (b x-d) 0)).
    apply: lt_le_trans sign _; by rewrite le_max lexx orbT.
  by rewrite full; exact: measure_measurable_whole measure_mu.
have same : [set x | t < v x] = [set x | t+d < `|u x-h|].
  have equivalent x : (t < Num.max (b x-d) 0) = (t+d < b x).
    rewrite lt_max (le_gtF sign) orbF ltrBrDl.
    by rewrite [d+t]addrC.
  apply/seteqP; split=> x.
  - change (is_true (t < Num.max (b x-d) 0) -> is_true (t+d < b x)).
    by rewrite equivalent.
  change (is_true (t+d < b x) -> is_true (t < Num.max (b x-d) 0)).
  by rewrite equivalent.
rewrite same.
exact: (@menne_6_1_lone_centred_superlevels R m U volume u h (t+d) mass Lu).
Qed.

End InterpolationEndpointCenteredCutoff.
