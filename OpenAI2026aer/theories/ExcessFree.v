(** OpenAI (2026), Lemma 5.2.
    Exponential behaviour off the reset set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import RadialDifferentiation ExcessRoof ExcessFuture.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessFree.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_near]: blueprint ex:envelope.
    Strict inequalities persist near a point of continuity. *)
Lemma aer_excess_near (f : line -> line) t y :
    {for t, continuous f} -> f t < y ->
    exists r : R, 0 < r /\ forall v, `|v-t| < r -> f v < y.
Proof.
move=> cf lt.
have pos : 0 < y-f t by rewrite subr_gt0.
have nb : nbhs (f t) (ball (f t) (y-f t)) by apply/nbhs_ballP; exists (y-f t).
have /nbhs_ballP[r rp close] := cf _ nb.
exists r; split=> // v small.
have hx : `|f t-f v| < y-f t by apply: close; change (is_true (`|t-v| < r)); rewrite distrC.
by rewrite ltr_norml in hx; move/andP: hx=> [lo hi]; lra.
Qed.

Local Notation top := (@aer_excess_future_maximum R).

(** Source for [aer_excess_future_free]: blueprint
    eq:ex:derivatives. A change of the maximum requires a
    maximiser in the intervening interval. *)
Lemma aer_excess_future_free (F : line -> line) (c b t z : R) :
    {for t, continuous F} -> top F c b t z -> F t < z ->
    exists r : R, 0 < r /\ forall u y, top F c b u y -> `|u-t| < r -> y = z.
Proof.
move=> cf ht below.
have [r [rp low]] := aer_excess_near cf below.
exists r; split=> // u y hu close.
rewrite ltr_norml in close; have [l h] := andP close.
case: (leP u t)=> ut.
- case: (aer_excess_future_drop ut hu ht)=> [//|[v [/andP[uv vt] -> lt _]]].
  have bad := low v (ltac:(by rewrite ltr_norml; apply/andP; split; lra)).
  by lra.
case: (aer_excess_future_drop (ltW ut) ht hu)=> [//|[v [/andP[tv vu] same _ _]]].
have bad := low v (ltac:(by rewrite ltr_norml; apply/andP; split; lra)).
by lra.
Qed.

Variables (a b K h : R) (A : line -> line).
Local Notation path t := (a <= t <= b).
Local Notation factor t v := (E (K*(t-v))).
Local Notation endp t := (factor t b * h).
Local Notation F := (fun t => E (-K*t)*A t).
Local Notation c := (E (-K*b)*h).

Variable I : line -> line.
Hypothesis env : aer_excess_envelope a b K h A I.

(** Source for [aer_excess_free_interval]: blueprint eq:ex:derivatives.
    On an open part of the path where I exceeds A, its
    logarithm has constant slope K. *)
Theorem aer_excess_free_interval t :
    path t -> {for t, continuous A} -> I t != A t ->
    exists r : R, 0 < r /\ forall u, path u -> `|u-t| < r ->
      I u = factor u t*I t.
Proof.
move=> it ca ne.
have cf : {for t, continuous (F : line -> line)}.
  apply: cvgM; last exact ca.
  exact (real_derivative_continuous_at (aer_inward_exponential_derivative (-K) t)).
have lt : F t < E (-K*t)*I t.
  by rewrite (ltr_pM2l (real_exponential_positive laws _)) lt_neqAle eq_sym ne
    (aer_excess_envelope_order env it).
have [r [rp loc]] := @aer_excess_future_free F c b t (E (-K*t)*I t)
  cf (aer_excess_envelope_roof env it) lt.
exists r; split=> // u iu close.
have same := loc u _ (aer_excess_envelope_roof env iu) close.
apply: (mulfI (lt0r_neq0 (real_exponential_positive laws (-K*u)))).
rewrite same mulrA -(real_exponential_add laws).
by have -> : -K*u+K*(u-t) = -K*t by ring.
Qed.
End ExcessFree.
