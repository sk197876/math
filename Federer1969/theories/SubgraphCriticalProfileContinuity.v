(** Federer (1969), 4.5.15, p. 511. The printed height is
    continuous for positive radii, including the zero-height
    joining radius. The explicit derivative magnitude is
    continuous wherever its positive-radius expression is used. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import RealMetricBackground RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealLogarithmDifferential ScalarDifferentialContinuity
  SubgraphCriticalLogProfile SubgraphCriticalProfileBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalProfileContinuity.
Variable R : realType.
Local Notation exp := (@RealExponential.exponential R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation T := (real_line_metric R).

Local Lemma critical_positive_argument_continuous (r : R) : 0 < r ->
  {for (r : T), continuous (fun s : T => (1+s^-1 : T))}.
Proof.
move=> hr.
have hId : {for (r : T), continuous (fun s : T => s)} by exact: cvg_id.
have hInv := @continuousV R T (fun s : T => s) r (lt0r_neq0 hr) hId.
exact: (cvgD (cvg_cst (1 : T)) hInv).
Qed.

(** Source for [subgraph_critical_log_profile_continuous]:
    continuity of the exact profile at every positive radius
    in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_log_profile_continuous (r : R) : 0 < r ->
  {for (r : T), continuous (fun s : T => (subgraph_critical_log_profile s : T))}.
Proof.
move=> hr.
pose u (s : T) := Num.max (1+s^-1) (exp 1).
have hU : {for (r : T), continuous (fun s : T => (u s : T))}.
  have hC : (fun _ : T => (exp 1 : T)) @ (r : T) --> (exp 1 : T).
    exact: cvg_cst.
  rewrite /u.
  exact: (@continuous_max R T (fun s : T => 1+s^-1) (fun _ : T => exp 1) r
    (critical_positive_argument_continuous hr) hC).
have hB : exp 1 <= u r by rewrite /u le_max lexx orbT.
have hE := real_exponential_positive laws 1.
have hU0 := lt_le_trans hE hB.
have hLog1 : 1 <= log (u r).
  by rewrite -{1}(real_logarithm_exponential laws 1) (real_logarithm_order hE hU0).
have hLog0 := lt_le_trans ltr01 hLog1.
have hInner := continuous_comp hU
  (scalar_differential_continuous_at (@real_logarithm_differential R _ hU0)).
exact: (continuous_comp hInner
  (scalar_differential_continuous_at (@real_logarithm_differential R _ hLog0))).
Qed.

(** Source for [subgraph_critical_log_decay_continuous]:
    positive-radius continuity of the magnitude in the
    gradient integral of Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_log_decay_continuous (r : R) : 0 < r ->
  {for (r : T), continuous (fun s : T => (subgraph_critical_log_decay s : T))}.
Proof.
move=> hr.
have hArg : 0 < 1+r^-1 by rewrite addr_gt0 ?ltr01 ?invr_gt0.
have hLog : {for (r : T), continuous (fun s : T => (log (1+s^-1) : T))}.
  exact: (continuous_comp (critical_positive_argument_continuous hr)
    (scalar_differential_continuous_at (@real_logarithm_differential R _ hArg))).
have hId : {for (r : T), continuous (fun s : T => s)} by exact: cvg_id.
have hAdd : {for (r : T), continuous (fun s : T => (s+1 : T))}.
  exact: (cvgD hId (cvg_cst (1 : T))).
have hProd : {for (r : T), continuous (fun s : T => (s*(s+1)*log (1+s^-1) : T))}.
  exact: (cvgM (cvgM hId hAdd) hLog).
apply: (@continuousV R T (fun s : T => s*(s+1)*log (1+s^-1)) r _ hProd).
have hPos := @subgraph_critical_log_decay_positive R r hr.
by rewrite /subgraph_critical_log_decay invr_gt0 in hPos; exact: lt0r_neq0 hPos.
Qed.
End SubgraphCriticalProfileContinuity.
