(** Menne (2010), proof of 3.1, p. 379.
    Weight a compact part of the varifold measure by
    a transverse test and project it tangentially.
    The weighted image is Radon, and its test integral
    is the original product-test integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanAdditiveGroup EuclideanClosedBallCompact MetricClosedBalls IsotropyGroupTopology
  CompactSupportFunctionUP RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasurePushforward
  RadonMeasureUP RadonBorelRegularity RadonCompactRestriction BorelRegularMeasureUP
  MeasureDensity MeasureDensityNullSets ContinuousRadonDensity RealFiniteDensityIntegral
  ContinuousRealIntegrandMeasurable RadonWeightedPushforwardIntegral
  MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  RadonCarriedProperPushforward CompactPushforwardSupport.
From Allard Require Import AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerWeightedProjection.
Variables (R : realType) (n : nat) (Y : metricType R).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation S := (real_line_metric R).
Variables (mu : set X -> \bar R) (K : set X) (p : X -> Y) (w : X -> R).
Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu) (compact_K : compact K).
Hypotheses (continuous_p : continuous p) (continuous_w : continuous (w : X -> S)).
Hypothesis locally_compact_Y : locally_compact (@setT Y).
Hypothesis nonnegative_w : forall x, 0 <= w x.
Local Notation muK := (measure_restrict mu K).
Local Notation W := (measure_with_density muK (real_total_integrand w)).
Local Notation rho := (measure_pushforward p W).

Theorem menne_flat_layer_weighted_projection :
  is_measure rho /\ is_radon_measure rho /\ forall phi : Y -> R,
    compactly_supported_continuous_functions phi ->
    is_measure_integral muK (real_total_integrand (fun x => phi (p x)*w x))
      (radon_value rho phi)%:E.
Proof.
have measure_K := measure_restrict_is_measure measure_mu K.
have radon_K := radon_measure_compact_restriction measure_mu radon_mu compact_K.
have positive_w := @continuous_radon_density_nonnegative R X muK measure_K w nonnegative_w.
have measure_W := measure_with_density_is_measure measure_K positive_w.
pose radius (j : nat) := (j.+1%:R : R).
pose closed_ball j := @metric_closed_ball R X (0 : X) (radius j).
pose open_ball j := [set x : X | mdist (0 : X) x < radius j].
have compact_closed_ball j : compact (closed_ball j) := @euclidean_closed_metric_ball_compact R n 0 (radius j).
have is_open j : open (open_ball j) := @metric_open_ball_open R X 0 (radius j).
have in_closed j : open_ball j `<=` closed_ball j := fun x hx => ltW hx.
have all_open : setT `<=` \bigcup_j open_ball j.
  move=> x _; exists (Num.bound (mdist (0 : X) x)); first exact: Logic.I.
  change (mdist (0 : X) x < (Num.bound (mdist (0 : X) x)).+1%:R).
  apply: lt_le_trans (archi_boundP (mdist_ge0 (0 : X) x)) _.
  by rewrite ler_nat leqnSn.
have all_closed : setT `<=` \bigcup_j closed_ball j.
  by move=> x /all_open [j _ hx]; exists j=> //; exact: in_closed j x hx.
have radon_W := @continuous_radon_density_radon R X muK measure_K radon_K
  w continuous_w nonnegative_w closed_ball open_ball compact_closed_ball is_open in_closed all_closed all_open.
have outside_null : muK (~` K) = 0%E.
  by apply: (@measure_restrict_outside_null R X mu measure_mu K (~` K))=> x outside; exact: outside.
have carried : W (~` K) = 0%E := measure_density_null_set measure_K
  (measure_with_density_laws muK (real_total_integrand w)) outside_null.
pose KT := [the topologicalType of set_type K].
have compact_KT : @compact KT setT.
  have h := @set_type_compact_preimage X K K compact_K (fun _ hx => hx).
  have -> : @setT KT = set_val @^-1` K.
    by apply/seteqP; split=> x _; [exact: set_valP |].
  exact: h.
have continuous_on_K (x : KT) := @continuous_comp KT X Y (@set_val X K) p x
  (@set_type_val_continuous X K x) (@continuous_p (set_val x)).
have proper_on_K := @compact_source_continuous_map_proper KT Y (fun x => p (set_val x))
  compact_KT (@metric_hausdorff R Y) continuous_on_K.
have measure_rho := measure_pushforward_is_measure p measure_W.
have radon_rho := @carried_proper_radon_pushforward R X Y W measure_W radon_W K carried p continuous_p
  (@metric_hausdorff R Y) locally_compact_Y proper_on_K.
split; first exact: measure_rho.
split; first exact: radon_rho.
move=> phi compact_phi.
have test := radon_value_integral measure_rho radon_rho compact_phi.
have continuous_test : continuous (fun x : X => (phi (p x) : S)).
  by move=> x; exact: continuous_comp (@continuous_p x) (compact_phi.1 (p x)).
have meas_test (beta : set X -> \bar R) (hm : is_measure beta) (hr : is_radon_measure beta) :
    is_measure_measurable_function beta (real_total_integrand (fun x => phi (p x))).
  exact: (@continuous_real_integrand_measurable R X beta _ hm (radon_borel_regular hm hr) continuous_test).
have transferred := (@real_total_pushforward_integral_iff R X Y W measure_W p phi
  (meas_test W measure_W radon_W) _).2 test.
have measurable_w := @continuous_radon_density_measurable R X muK measure_K radon_K w continuous_w.
exact: ((@real_finite_density_integral_iff R X muK W measure_K w (fun x => phi (p x))
  (measure_with_density_laws muK (real_total_integrand w)) measurable_w positive_w
  (meas_test muK measure_K radon_K) _).1 transferred).
Qed.

End FlatLayerWeightedProjection.
