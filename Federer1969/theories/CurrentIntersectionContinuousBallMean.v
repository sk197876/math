(** Federer (1969), 4.3.20, p. 461. The normalized ball
    actions converge everywhere when the fibre action is
    continuous. The normalization is the one in 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  MetricClosedBalls InnerMetric BorelRegularMeasureUP TopologicalBorel
  EuclideanLebesgueDimensions EuclideanBallVolume MeasureUP MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  SummableRealFunctionUP FiniteSubsetRealConstantBounds MapSliceLimitExtension MapSliceBallForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionContinuousBallMean.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation U := (@setT X).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation B y r := (@metric_closed_ball R [the metricType R of XT] y r).
Local Notation mass r := (euclidean_unit_ball_volume R n * r^+n).

(** Source for [current_intersection_continuous_ball_mean]:
    the everywhere limit in Federer 4.3.20, p. 461, by the
    estimate of the actual ball integral of 4.3.1, p. 437,
    and the ball volume in 2.7.16, p. 135. *)
Lemma current_intersection_continuous_ball_mean (u : X -> R) y (a : R -> R) :
  norm_class_zero N (fun t : R^o => `|t|) U u ->
  (forall r, 0<r -> is_measure_subset_integral mu (B y r) (real_total_integrand u) (a r)%:E) ->
  map_slice_radial_limit (fun r => (mass r)^-1 * a r) (u y).
Proof.
move=> hu hI e he.
have he0 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
have [delta [hDelta hCont]] := (hu y Logic.I).2 (e/2) he0.
exists delta; split=> // r hr hrd.
have hMass : 0 < mass r.
  by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
have hMeas : measure_measurable mu (B y r).
  apply: (borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R n)).
  exact: (@closed_borel_set XT (B y r) (@metric_closed_ball_closed R [the metricType R of XT] y r)).
have hBound x (hx : B y r x) : u y-e/2 <= u x <= u y+e/2.
  have hClose : N (x-y) < delta.
    have hx0 : N (y-x) <= r := hx.
    rewrite (real_seminorm_subtract hN.1).
    exact: (le_lt_trans hx0 hrd).
  have h := hCont (x-y) Logic.I hClose.
  change (is_true (`|u (y+(x-y))-u y| < e/2)) in h.
  rewrite [y+(x-y)]addrC subrK ltr_norml in h.
  case/andP: h=> hlo hhi; apply/andP; split; lra.
have eI : real_total_integrand u = partial_function_total (fun x => (u x)%:E).
  apply: partial_function_graph_extensionality=> x v.
  by rewrite real_total_integrand_graph.
have hIr := hI r hr.
rewrite eI in hIr.
have hb := @finite_subset_real_constant_bounds R X mu hm (B y r) u (mass r) (a r)
  (u y-e/2) (u y+e/2) hMeas (@map_slice_ball_volume R n y r (ltW hr)) hBound hIr.
have hLow : u y-e/2 <= (mass r)^-1 * a r.
  rewrite [((mass r)^-1 * a r)]mulrC (ler_pdivlMr _ _ hMass) ?[mass r * _]mulrC.
  exact: (andP hb).1.
have hHigh : (mass r)^-1 * a r <= u y+e/2.
  rewrite [((mass r)^-1 * a r)]mulrC (ler_pdivrMr _ _ hMass) ?[mass r * _]mulrC.
  exact: (andP hb).2.
rewrite ltr_norml; apply/andP; split; lra.
Qed.
End CurrentIntersectionContinuousBallMean.
