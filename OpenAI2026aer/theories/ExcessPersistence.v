(** OpenAI (2026), Section 5. Persistence on a fixed stage. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessPersistence.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).



Variables (l r : R) (P : R -> Prop).
Local Notation stage := (fun t => l <= t <= r).

(** Source for [aer_excess_persistence]: blueprint ex:barrier.
    A property which is locally constant on a stage
    persists up to and including the last time. *)
Theorem aer_excess_persistence :
    l <= r -> P l ->
    (forall t, stage t -> exists h, 0 < h /\
      forall u, stage u -> `|u-t| < h -> (P u <-> P t)) ->
    P r.
Proof.
move=> lr start same.
pose idx := fun t => if asbool (P t) then (0 : R) else 1.
pose p := fun t : line => Num.max l (Num.min r t).
have ran t : stage (p t).
  by rewrite /p le_max lexx ge_max lr ge_min lexx.
have cp : continuous (p : line -> line).
  move=> t; apply: (@continuous_max R line (fun _ => l) (fun u => Num.min r u) t).
  - exact: cvg_cst.
  apply: (@continuous_min R line (fun _ => r) id t); [exact: cvg_cst|exact: cvg_id].
pose f := fun t : line => (idx (p t) : line).
have cf : continuous f.
  move=> t S hs.
  have [h [hp hold]] := same (p t) (ran _).
  have nb : nbhs (p t) (ball (p t) h) by apply/nbhs_ballP; exists h.
  have /nbhs_ballP[k kp small] := cp t _ nb.
  apply/nbhs_ballP; exists k=> // u hu.
  have close : `|p u-p t| < h by rewrite distrC; exact (small _ hu).
  have [left right] := hold (p u) (ran _) close.
  have equal : asbool (P (p u)) = asbool (P (p t)).
    by apply/idP/idP; move/asboolP=> ok; apply/asboolP; [apply: left|apply: right].
  change (S (idx (p u))).
  rewrite /idx equal; exact (nbhs_singleton hs).
case: (pselect (P r))=> // missing.
have low : f l <= 1/2.
  have one : asbool (P l) by apply/asboolP.
  by rewrite /f /p min_r // maxxx /idx one; lra.
have high : 1/2 <= f r.
  have zero : asbool (P r) = false by apply/negbTE; apply/negP=> /asboolP.
  by rewrite /f /p minxx max_r // /idx zero; lra.
have [t [_ bad]] := aer_excess_intermediate lr (fun u _ => cf u) low high.
by rewrite /f /idx in bad; case: ifP bad=> _; lra.
Qed.
End ExcessPersistence.
