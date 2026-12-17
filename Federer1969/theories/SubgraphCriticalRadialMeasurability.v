(** Federer (1969), 4.5.15, p. 511. The supported scalar powers in
    the spatial and radial integrals are Borel measurable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module realfun.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology RealMetricBackground CovariantMeasureOpenMeasurability
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes LebesgueScalarMeasure
  MeasureUP MeasurableFunctionUP SummableRealFunctionUP TopologicalBorel
  RealPower RealPowerDifferential ScalarDifferentialContinuity
  SubgraphCriticalLogProfile SubgraphCriticalProfileBounds SubgraphCriticalProfileContinuity
  SubgraphCriticalCutoffMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalRadialMeasurability.
Variable R : realType.
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation h := (@subgraph_critical_log_profile R).
Local Notation d := (@subgraph_critical_log_decay R).
Local Notation L := (real_line_metric R).

(** Source for [subgraph_critical_radial_band_borel]: the branch on
    0<r<k in Federer 4.5.15, p. 511, used with 2.3.2, p. 73. *)
Lemma subgraph_critical_radial_band_borel (T : topologicalType)
    (u : T -> L) (a : R) :
  continuous u -> borel_set [set x : T | (a < u x < k)%R].
Proof.
move=> hu.
have e : [set x : T | (a < u x < k)%R] =
    [set x : T | a < u x] `&` [set x : T | u x < k].
  apply/seteqP; split=> x /=; first by move=> /andP hX.
  by move=> hX; exact: (introT andP hX).
rewrite e; apply: open_borel_set; apply: openI.
- exact: (@real_strict_upper_level_open R T u a hu).
- exact: (@real_strict_lower_level_open R T u k hu).
Qed.

(** Source for [subgraph_critical_norm_continuous]: continuity of the
    Euclidean radial coordinate of Federer 3.2.13, p. 250. *)
Lemma subgraph_critical_norm_continuous n :
  continuous (fun x : inner_metric_space (@euclidean_inner_productP R n) =>
    (inner_norm (@euclidean_inner_productP R n) x : L)).
Proof.
have e : (fun x : inner_metric_space (@euclidean_inner_productP R n) =>
    (inner_norm (@euclidean_inner_productP R n) x : L)) =
    (fun x : inner_metric_space (@euclidean_inner_productP R n) => (`|x| : L)).
  by apply: funext=> x; rewrite inner_norm_topologyE.
rewrite e; exact: norm_continuous.
Qed.

(** Source for [subgraph_critical_height_power_measurable]: the
    finite powers of the height in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_height_power_measurable n (q : R) :
  is_measure_measurable_function (@euclidean_lebesgue_measure R n)
    (real_total_integrand (fun x : R_n R n =>
      let r := inner_norm (@euclidean_inner_productP R n) x in
      if 0 < r < k then real_power (h r) q else 0)).
Proof.
pose E := inner_metric_space (@euclidean_inner_productP R n).
pose u (x : E) := inner_norm (@euclidean_inner_productP R n) x.
have hu : continuous (u : E -> L) := @subgraph_critical_norm_continuous n.
apply: (@subgraph_critical_scalar_cutoff_measurable R E
  (@euclidean_lebesgue_measure R n) (euclidean_lebesgue_is_measure R n)
  (@euclidean_borel_measurable R n) (fun x => 0 < u x < k)
  (fun x => real_power (h (u x)) q)).
- exact: subgraph_critical_radial_band_borel hu.
- move=> x hx.
  have hr := (andP hx).1.
  have hh := continuous_comp (hu x) (@subgraph_critical_log_profile_continuous R _ hr).
  have hPos := @subgraph_critical_log_profile_positive R (u x) hx.
  exact: (continuous_comp hh
    (scalar_differential_continuous_at (@real_power_differential R q _ hPos))).
Qed.

(** Source for [subgraph_critical_decay_power_measurable]: the
    integrand |Df|^n in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_decay_power_measurable n m :
  is_measure_measurable_function (@euclidean_lebesgue_measure R n)
    (real_total_integrand (fun x : R_n R n =>
      let r := inner_norm (@euclidean_inner_productP R n) x in
      if 0 < r < k then (d r)^+m else 0)).
Proof.
pose E := inner_metric_space (@euclidean_inner_productP R n).
pose u (x : E) := inner_norm (@euclidean_inner_productP R n) x.
have hu : continuous (u : E -> L) := @subgraph_critical_norm_continuous n.
apply: (@subgraph_critical_scalar_cutoff_measurable R E
  (@euclidean_lebesgue_measure R n) (euclidean_lebesgue_is_measure R n)
  (@euclidean_borel_measurable R n) (fun x => 0 < u x < k)
  (fun x => (d (u x))^+m)).
- exact: subgraph_critical_radial_band_borel hu.
- move=> x hx.
  have hD := continuous_comp (hu x) (@subgraph_critical_log_decay_continuous R _ (andP hx).1).
  have hNat : continuous (fun b : L => (b^+m : L)) by move=> b; exact: exprn_continuous.
  exact: (continuous_comp hD (hNat (d (u x)))).
Qed.

(** Source for [subgraph_critical_weighted_decay_measurable]:
    the one-dimensional radial Jacobian times |h'|^n in
    Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_weighted_decay_measurable j m :
  is_measure_measurable_function (@lebesgue_scalar_measure R)
    (real_total_integrand (fun r : R =>
      if 0 < r < k then (d r)^+m * r^+j else 0)).
Proof.
have hId : continuous (fun r : L => r) by move=> r; exact: cvg_id.
have hNat i : continuous (fun b : L => (b^+i : L)) by move=> b; exact: exprn_continuous.
apply: (@subgraph_critical_scalar_cutoff_measurable R L
  (@lebesgue_scalar_measure R) (lebesgue_scalar_is_measure R)
  (@lebesgue_scalar_borel_measurable R) (fun r => 0 < r < k)
  (fun r => (d r)^+m * r^+j)).
- exact: subgraph_critical_radial_band_borel hId.
- move=> r hr.
  have hD := @subgraph_critical_log_decay_continuous R r (andP hr).1.
  exact: (cvgM (continuous_comp hD (hNat m (d r))) (hNat j r)).
Qed.
End SubgraphCriticalRadialMeasurability.
