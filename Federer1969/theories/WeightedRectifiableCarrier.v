(** Federer (1969), 4.1.28(4)–(5), pp. 385–386:
    weighting the original rectifiable carrier preserves
    its countable measure-rectifiability. This supporting
    implication uses the original definitions in
    3.2.14, pp. 251–252, and the
    null-set rule for densities from 2.4.10,
    p. 85. No new parametrization is chosen. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RectifiableSetUP MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureDensityUP MeasureDensityNullSets
  PartialFunctionUP ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [weighted_rectifiable_carrier]: the
    measure-rectifiability clause of 4.1.28(5),
    p. 385, follows from the original
    carrier and the exact density measure.
    The target set retains its original
    finite-mass hypothesis; no measurability of
    either carrier or target is needed here. *)
Theorem weighted_rectifiable_carrier (R : realType) (X : metricType R)
    m (mu nu : set X -> \bar R) (B E : set X)
    (h : partial_function X (extended_real_line R)) :
  is_measure_m_rectifiable mu m B ->
  is_measure_density (measure_restrict mu B) h nu ->
  is_measure nu -> (nu E < +oo)%E ->
  is_measure_m_rectifiable nu m E.
Proof.
move=> [[hMu [S [hS hLoss]]] _] hDensity hNu hFinite.
split; last exact: hFinite.
split; first exact: hNu.
exists S; split; first exact: hS.
have hBaseNull : measure_restrict mu B (~` S) = 0%E.
  change (mu (B `&` ~` S) = 0%E).
  by rewrite -setDE.
have hNull : nu (~` S) = 0%E :=
  @measure_density_null_set R X (measure_restrict mu B) nu
    (measure_restrict_is_measure hMu B) h (~` S) hDensity hBaseNull.
exact (@measure_null_subset R X nu hNu (E `\` S) (~` S) (fun x hx => hx.2) hNull).
Qed.
