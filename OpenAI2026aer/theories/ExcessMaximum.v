(** OpenAI (2026), Lemmas 5.2 and 5.5.
    First and last passages through a level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMaximum.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Local Notation segment a b := [set t : line | a <= t <= b].

(** Source for [aer_excess_maximum]: blueprint eq:ex:future.
    The value of the function outside the interval plays
    no role in the maximum. *)
Lemma aer_excess_maximum (a b : R) (f : line -> line) :
    a <= b -> (forall t, a <= t <= b -> {for t, continuous f}) ->
    exists v, a <= v <= b /\ forall t, a <= t <= b -> f t <= f v.
Proof.
move=> ab cf.
have ne : segment a b !=set0 by exists a; rewrite /= lexx.
apply: (@continuous_compact_relative_maximum R line (segment a b) f
  ne (@segment_compact R a b)).
by apply: continuous_in_subspaceT=> t /asboolP ht; exact (cf _ ht).
Qed.

(** Source for [aer_excess_extension]: blueprint ex:envelope.
    Extend the level function constantly on either side
    of the path. *)
Lemma aer_excess_extension (a b : R) (f : line -> line) :
    a <= b -> (forall t, a <= t <= b -> {for t, continuous f}) ->
    exists g : line -> line, continuous g /\ forall t, a <= t <= b -> g t = f t.
Proof.
move=> ab cf.
pose P := fun t : line => Num.max a (Num.min b t).
have ran t : a <= P t <= b.
  by rewrite /P le_max lexx ge_max ab ge_min lexx.
have cp : continuous (P : line -> line).
  move=> t; apply: (@continuous_max R line (fun _ => a) (fun u => Num.min b u) t).
  - exact: cvg_cst.
  apply: (@continuous_min R line (fun _ => b) id t); [exact: cvg_cst|exact: cvg_id].
exists (fun t => f (P t)); split.
- move=> t; exact (@continuous_comp line line line P f t (cp t) (cf _ (ran t))).
by move=> t /andP[at0 tb]; rewrite /P min_r // max_r.
Qed.

(** Source for [aer_excess_intermediate]: blueprint
    ex:envelope and ex:bands. The level is reached on
    any interval bracketing its value. *)
Lemma aer_excess_intermediate (a b h : R) (f : line -> line) :
    a <= b -> (forall t, a <= t <= b -> {for t, continuous f}) ->
    f a <= h -> h <= f b -> exists t, a <= t <= b /\ f t = h.
Proof.
move=> ab cf lo hi.
have [g [cg same]] := aer_excess_extension ab cf.
have ba : Num.min (g a) (g b) <= h <= Num.max (g a) (g b).
  rewrite (same a (ltac:(by rewrite lexx))) (same b (ltac:(by rewrite lexx andbT))).
  by rewrite ge_min le_max lo hi orbT.
have [t it eqn] := @IVT R g a b h ab (continuous_subspaceT cg) ba.
move: it; rewrite /= in_itv /= => it.
by exists t; rewrite -eqn (same _ it).
Qed.

(** Source for [aer_excess_hits]: blueprint ex:envelope,
    ex:bands and pk:witnesses. The set of times attaining
    a prescribed intermediate value is nonempty and compact. *)
Lemma aer_excess_hits (a b h : R) (f : line -> line) :
    a <= b -> (forall t, a <= t <= b -> {for t, continuous f}) ->
    f a <= h -> h <= f b ->
    exists t u, [ /\ a <= t <= b, f t = h, a <= u <= b, f u = h &
      forall x, a <= x <= b -> f x = h -> t <= x <= u ].
Proof.
move=> ab cf lo hi.
have [v [hv eqn]] := aer_excess_intermediate ab cf lo hi.
have [g [cg same]] := aer_excess_extension ab cf.
pose K := (segment a b) `&` (g @^-1` [set h]).
have ne : K !=set0 by exists v; split=> //; change (g v = h); rewrite same.
have ck : compact K.
  apply: (compact_closedI (@segment_compact R a b)).
  apply: ((@continuous_closedP line line _).1 cg).
  apply: accessible_closed_set1; apply: hausdorff_accessible.
  exact: (@metric_hausdorff R [the metricType R of line]).
have neg : continuous (fun t : line => (-t:R^o)) by move=> t; exact: cvgN cvg_id.
have pos : continuous (fun t : line => (t:R^o)) by move=> t; exact: cvg_id.
have [t [[it et] bot]] := continuous_compact_maximum ne ck neg.
have [u [[iu eu] top]] := continuous_compact_maximum ne ck pos.
exists t,u; split=> //.
- by rewrite -(same t it).
- by rewrite -(same u iu).
move=> x ix ex; have kx : K x by split=> //; change (g x = h); rewrite same.
by apply/andP; split; [rewrite -lerN2; exact (bot x kx)|exact (top x kx)].
Qed.
End ExcessMaximum.
