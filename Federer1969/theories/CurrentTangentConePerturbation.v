(** Federer (1969), 4.3.17(1), p. 458. A variation error with
    zero m-density preserves every zero-density exceptional set
    at the base point in the original definition of Tan^m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal lra topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureBasic
  MetricDensities MetricDensityZeroPowerMass MeasureApproximateTangentUP
  MeasureRestriction PartialFunctionUP
  MetricClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentZeroControl.
Variable R : realType.
Variable X : metricType R.
Variable m : nat.
Variables (mu eta sigma : set X -> \bar R) (a : X).
Hypotheses (hMu : is_measure mu) (hEta : is_measure eta)
  (hSigma : is_measure sigma).
Hypothesis hUpper : forall A, (mu A <= eta A + sigma A)%E.
Hypothesis hZero : partial_function_graph
  (@metric_density R X m (measure_restrict sigma setT)) a 0%E.

(** Source for [current_tangent_zero_control]: the mass comparison
    in the last step of Federer 4.3.17(1), p. 458, applied to each
    exceptional set in the tangent definition 3.2.16, p. 252. *)
Lemma current_tangent_zero_control (A : set X) :
  partial_function_graph (@metric_density R X m
    (measure_restrict eta A)) a 0%E ->
  partial_function_graph (@metric_density R X m
    (measure_restrict mu A)) a 0%E.
Proof.
move=> hA.
apply: (@small_power_mass_metric_zero_density R X m mu A a hMu).
move=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [d [hd hD]] := @metric_zero_density_small_power_mass R X m eta
  A a hEta hA (e / 2) he2.
have [s [hs hS]] := @metric_zero_density_small_power_mass R X m sigma
  setT a hSigma hZero (e / 2) he2.
exists (Num.min d s); split; first by rewrite lt_min hd hs.
move=> r /andP [hr hMin].
have hRd : (0 < r <= d)%R.
  apply/andP; split=> //.
  apply: le_trans (ltW hMin) _.
  by rewrite ge_min lexx.
have hRs : (0 < r <= s)%R.
  apply/andP; split=> //.
  apply: le_trans (ltW hMin) _.
  by rewrite ge_min lexx orbT.
pose Ball := @metric_closed_ball R X a r.
have hU := hUpper (A `&` Ball).
have hDS := @measure_mono R X sigma hSigma (A `&` Ball)
  (setT `&` Ball) (fun x hx => conj Logic.I hx.2).
have hI := leeD (hD r hRd) (le_trans hDS (hS r hRs)).
apply: le_trans hU _.
by move: hI; rewrite -EFinD -mulrDl -splitr.
Qed.
End CurrentTangentZeroControl.

(** Source for [current_tangent_cone_perturbation]: the original
    tangent cone before and after the zero-density error in the
    final comparison of Federer 4.3.17(1), p. 458. *)
Lemma current_tangent_cone_perturbation (R : realType) (X : lmodType R)
    (N : X -> R) (hN : is_real_norm N) m (mu eta sigma : set X -> \bar R)
    (a : X) :
  is_measure mu -> is_measure eta -> is_measure sigma ->
  (forall A, (mu A <= eta A + sigma A)%E) ->
  (forall A, (eta A <= mu A + sigma A)%E) ->
  partial_function_graph (@metric_density R (real_norm_metric_space hN)
    m (measure_restrict sigma setT)) a 0%E ->
  measure_approximate_tangent_cone hN mu m a =
  measure_approximate_tangent_cone hN eta m a.
Proof.
move=> hMu hEta hSigma hMuEta hEtaMu hZero.
pose XT := real_norm_metric_space hN.
apply/seteqP; split=> x hx A hA.
- apply: hx.
  exact: (@current_tangent_zero_control R XT m mu eta sigma a
    hMu hEta hSigma hMuEta hZero _ hA).
apply: hx.
exact: (@current_tangent_zero_control R XT m eta mu sigma a
  hEta hMu hSigma hEtaMu hZero _ hA).
Qed.
