(** OpenAI (2026), proof of Proposition 5.4 and Lemma 6.1.
    Comparison on a closed interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactRelativeMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessComparison.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_support]: blueprint
    eq:ex:derivatives. A differentiable function above f
    on a right neighbourhood has the same value at t. *)
Definition aer_excess_support (f : R -> R) (t b d : R) :=
  exists (g : R -> R) (r : R), [ /\ diff g t d, 0 < r, g t = f t &
    forall u, t < u <= b -> u-t < r -> f u <= g u ].

(** Source for [aer_excess_support_step]: blueprint
    eq:ex:barrier-derivative and pk:witnesses. At a point
    with a nonpositive upper support derivative, some
    arbitrarily short forward secant has slope below e. *)
Lemma aer_excess_support_step (f : R -> R) (t b d e : R) :
    t < b -> d <= 0 -> 0 < e -> aer_excess_support f t b d ->
    exists u, t < u <= b /\ f u-f t < e*(u-t).
Proof.
move=> tb dn ep [g [r [dg rp same upper]]].
have [s [sp near]] := dg e ep.
pose m := Num.min r (Num.min s (b-t)).
have mp : 0 < m by rewrite /m !lt_min rp sp subr_gt0 tb.
pose h := m/2.
have hp : 0 < h by rewrite /h; lra.
have hs : h < m by rewrite /h; lra.
rewrite /m !lt_min in hs; move/andP: hs=> [hr /andP[hs hb]].
have bound := near h (ltac:(by rewrite (gtr0_norm hp) hp hs)).
rewrite ltr_norml in bound; move/andP: bound=> [_ hi].
have sec : (g (t+h)-g t)/h < e by lra.
rewrite ltr_pdivrMr // in sec.
have at0 : t < t+h <= b by apply/andP; split; lra.
exists (t+h); split=> //.
have le := upper _ at0 (ltac:(by rewrite [t+h]addrC addrK)).
by rewrite same in sec; rewrite [t+h-t]addrAC subrr add0r; lra.
Qed.

(** Source for [aer_excess_upper_support]: blueprint
    eq:ex:derivatives and pk:witnesses. A continuous
    function with nonpositive upper support derivatives
    cannot increase. Maximise e times the variable minus
    the function on the closed interval. *)
Theorem aer_excess_upper_support (a b : R) (f : line -> line) :
    a <= b ->
    (forall x, a <= x <= b -> {for x, continuous f}) ->
    (forall t, a <= t < b -> exists d, d <= 0 /\ aer_excess_support f t b d) ->
    f b <= f a.
Proof.
move=> ab cf bound.
case: (eqVneq a b)=> [->|ne]; first exact (lexx _).
have pos : a < b by rewrite lt_neqAle ne ab.
rewrite leNgt; apply/negP=> up.
pose e := ((f b-f a)/(b-a))/2.
have gap : 0 < b-a by rewrite subr_gt0.
have ep : 0 < e by rewrite /e !divr_gt0 ?ltr0n // subr_gt0.
have gain : e*(b-a) < f b-f a.
  rewrite /e mulrAC divfK ?gt_eqF //; lra.
pose S := [set x : line | a <= x <= b].
pose F := fun x : line => (e*x-f x : R^o).
have ca : S a by rewrite /S /= lexx.
have cont : {within S, continuous F}.
  apply: continuous_in_subspaceT=> x /asboolP sx.
  apply: cvgB; last exact (cf _ sx).
  by apply: cvgM; [exact: cvg_cst|exact: cvg_id].
have [t [st top]] := @continuous_compact_relative_maximum R line S F
  (ex_intro _ a ca) (@segment_compact R a b) cont.
have [at0 tb] := andP st.
have lt : t < b.
  rewrite lt_neqAle tb andbT; apply/eqP=> eqn.
  have le := top _ ca; rewrite /F eqn in le.
  by rewrite mulrBr in gain; lra.
have [d [dn sup0]] := bound _ (introT andP (conj at0 lt)).
have [u [tu high]] := aer_excess_support_step lt dn ep sup0.
have [lo hi] := andP tu.
have su : S u by apply/andP; split=> //; exact (le_trans at0 (ltW lo)).
have le := top _ su; rewrite /F in le.
by rewrite mulrBr in high; lra.
Qed.

(** Source for [aer_excess_nonincrease]: blueprint
    eq:ex:bank. Apply the comparison directly to f. *)
Corollary aer_excess_nonincrease (a b : R) (f : line -> line) :
    a <= b ->
    (forall x, a <= x <= b -> {for x, continuous f}) ->
    (forall t, a <= t < b -> exists d, d <= 0 /\ diff f t d) ->
    f b <= f a.
Proof.
move=> ab cf bound; apply: (aer_excess_upper_support ab cf)=> t at0.
have [d [dn dg]] := bound _ at0.
exists d; split=> //; exists f,1; split=> //; exact: ltr01.
Qed.
End ExcessComparison.
