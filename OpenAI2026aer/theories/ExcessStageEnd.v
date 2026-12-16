(** OpenAI (2026), Section 5. The end of a stage. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessBarrier ExcessMerger ExcessMergePair ExcessMergeTime ExcessState.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessStageEnd.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variable X : metricType R.
Variables (P Q : nat) (v a0 A h : R) (a I Z f : R -> R)
  (U : seq X -> R -> R) (lists : R -> set X).
Local Notation F := (@aer_excess_barrier R).
Local Notation err := (fun t => ((a t)^+P)^-1*I t).
Local Notation multi := (fun w : seq X => (1 < size w)%N).
Local Notation tol := (fun p t => p*h*Num.sqrt (I t)).
Local Notation next := (@aer_excess_merge_coefficient R).



Variables (W : seq X) (p l r : R) (G D : R -> R) (ready : R -> R -> Prop).
Local Notation state := (@aer_excess_state R X P Q v a0 A h a I Z f U lists).
Local Notation stage := (fun t => l <= t <= r).
Local Notation represented := (fun t => forall w, w \in W ->
  exists x, lists t x /\ mdist w x <= tol p t).
Local Notation comp := (fun t H : R =>
  ((multi W = false -> H = 0) /\
    (multi W -> 0 <= G t /\ 40 <= a t/64*G t /\ f t+G t*H <= err t))).

(** Source for [aer_excess_stage_values]: blueprint eq:ex:transition.
    Keep the estimate for the weighted transition tilt
    at every time of the closed stage. *)
Definition aer_excess_stage_values (H : R -> R) :=
  forall t, stage t -> [ /\ 0 <= H t <= D t, comp t (H t) & ready t (H t) ].

(** Source for [aer_excess_stage_source]: blueprint ex:bands.
    The preceding source estimate extends over the
    entire stage, while several wells remain. *)
Theorem aer_excess_stage_source (H : R -> R) :
    state W p l -> aer_excess_stage_values H -> multi W ->
    forall t, v <= t <= r -> f t <= err t.
Proof.
move=> first values many t /andP[vt tr].
case: (ltP t l)=> tl.
- have [_ initial] := aer_excess_state_history first many.
  exact (initial t (introT andP (conj vt tl))).
have [hd [_ several] _] := values t (introT andP (conj tl tr)).
have [gn [_ pay]] := several many.
by apply: (le_trans _ pay); rewrite lerDl (mulr_ge0 gn (andP hd).1).
Qed.

(** Source for [aer_excess_stage_end]: blueprint ex:bands.
    Keep the same wells and coefficient up to the
    possible merger time. *)
Theorem aer_excess_stage_end :
    l <= r -> state W p l ->
    (forall t, stage t ->
      0 <= F (multi W) p (a t) (I t) (Z t) (U W t) /\ represented t) ->
    (exists H, aer_excess_stage_values H) -> state W p r.
Proof.
move=> lr start step [H values].
have [last covered] := step r (introT andP (conj lr (lexx _))).
destruct start as [uq size0 low first moment history].
constructor=> // many.
split; first exact (history many).1.
move=> t /andP[vt tr].
apply: (@aer_excess_stage_source H _ values many t
  (introT andP (conj vt (ltW tr)))).
by constructor.
Qed.
End ExcessStageEnd.
