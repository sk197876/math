(** OpenAI (2026), Lemmas 5.2 and 5.5.
    First crossings and traversals of a band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessCrossing.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_first_crossing]: blueprint ex:envelope.
    Stop when the level first attains h. The level remains
    strictly below h throughout the preceding interval. *)
Lemma aer_excess_first_crossing (a b h : R) (f : line -> line) :
    a <= b -> (forall t, a <= t <= b -> {for t, continuous f}) ->
    f a < h -> h <= f b -> exists v,
      [ /\ a < v <= b, f v = h & forall t, a <= t < v -> f t < h ].
Proof.
move=> ab cf lo hi.
have [v [u [iv eqn _ _ first]]] := aer_excess_hits ab cf (ltW lo) hi.
have [av vb] := andP iv.
have av0 : a < v.
  by rewrite lt_neqAle av andbT; apply/eqP=> eq; rewrite eq eqn ltxx in lo.
exists v; split=> //; first by rewrite av0 vb.
move=> t /andP[at0 tv].
have tb := le_trans (ltW tv) vb.
rewrite ltNge; apply/negP=> ht.
have [x [ix hit]] := aer_excess_intermediate at0
  (fun s is0 => cf s (introT andP (conj (andP is0).1 (le_trans (andP is0).2 tb))))
  (ltW lo) ht.
have vx := (andP (first _ (introT andP (conj (andP ix).1
  (le_trans (andP ix).2 tb))) hit)).1.
by have xt := (andP ix).2; lra.
Qed.

(** Source for [aer_excess_last_crossing]: blueprint ex:bands.
    The last hit of the lower boundary of a band is followed
    by an interval strictly above it. *)
Lemma aer_excess_last_crossing (a b h : R) (f : line -> line) :
    a <= b -> (forall t, a <= t <= b -> {for t, continuous f}) ->
    f a <= h -> h < f b -> exists u,
      [ /\ a <= u < b, f u = h & forall t, u < t <= b -> h < f t ].
Proof.
move=> ab cf lo hi.
have [v [u [_ _ iu eqn last]]] := aer_excess_hits ab cf lo (ltW hi).
have [au ub] := andP iu.
have ub0 : u < b.
  by rewrite lt_neqAle ub andbT; apply/eqP=> eq; rewrite -eq eqn ltxx in hi.
exists u; split=> //; first by rewrite au ub0.
move=> t /andP[ut tb].
have at0 := le_trans au (ltW ut).
rewrite ltNge; apply/negP=> ht.
have [x [ix hit]] := aer_excess_intermediate tb
  (fun s is0 => cf s (introT andP (conj (le_trans at0 (andP is0).1) (andP is0).2)))
  ht (ltW hi).
have xu := (andP (last _ (introT andP (conj (le_trans at0 (andP ix).1)
  (andP ix).2)) hit)).2.
by have tx := (andP ix).1; lra.
Qed.

(** Source for [aer_excess_band_traversal]: blueprint
    ex:bands and pk:witnesses. A traversal needs no
    monotonicity of the level between its two endpoints. *)
Theorem aer_excess_band_traversal (a b p q : R) (f : line -> line) :
    a <= b -> (forall t, a <= t <= b -> {for t, continuous f}) ->
    f a <= p -> p < q -> q <= f b ->
    exists u v, [ /\ a <= u < v, v <= b, f u = p, f v = q &
      forall t, u <= t <= v -> p <= f t <= q ].
Proof.
move=> ab cf lo gap hi.
have [v [/andP[av vb] eqn before]] :=
  aer_excess_first_crossing ab cf (le_lt_trans lo gap) hi.
have [u [/andP[au uv] same after]] := aer_excess_last_crossing (ltW av)
  (fun s is0 => cf s (introT andP (conj (andP is0).1 (le_trans (andP is0).2 vb))))
  lo (ltac:(by rewrite eqn)).
exists u,v; split=> //; first by rewrite au uv.
move=> t /andP[ut tv]; apply/andP; split.
- case: (eqVneq u t)=> [<-|ne]; first by rewrite same.
  apply: ltW; apply: after; by rewrite lt_neqAle ne ut tv.
case: (eqVneq t v)=> [->|ne]; first by rewrite eqn.
apply: ltW; apply: before; by rewrite (le_trans au ut) lt_neqAle ne tv.
Qed.
End ExcessCrossing.
