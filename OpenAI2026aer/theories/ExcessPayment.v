(** OpenAI (2026), Lemma 5.2.
    Lower bound for the mass at a maximiser of the charge. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ExcessComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessPayment.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_bank]: blueprint eq:ex:bank.
    Domination of the derivatives preserves the initial
    order over the whole interval. *)
Lemma aer_excess_bank (a b : R) (A Z dA dZ : R -> R) :
    a <= b -> Z a <= A a ->
    (forall t, a <= t <= b -> diff A t (dA t)) ->
    (forall t, a <= t <= b -> diff Z t (dZ t)) ->
    (forall t, a <= t < b -> dZ t <= dA t) -> Z b <= A b.
Proof.
move=> ab start da dz le.
have derivative t (it : a <= t <= b) :=
  has_real_curve_derivative_subtract (dz _ it) (da _ it).
suffices bound : Z b-A b <= Z a-A a by lra.
apply: (@aer_excess_nonincrease R a b (fun t => (Z t-A t : line)) ab
  (fun t it => real_derivative_continuous_at (derivative _ it)))=> t it.
exists (dZ t-dA t); split; first by rewrite subr_le0 (le _ it).
exact (derivative _ (introT andP (conj (andP it).1 (ltW (andP it).2)))).
Qed.

(** Source for [aer_excess_source_drop]: blueprint ex:envelope.
    Integrate the upper bound on the derivative until the
    end of the short interval. Nonnegativity there bounds
    the possible loss of the source. *)
Lemma aer_excess_source_drop (t h A G : R) (Z dZ : R -> R) :
    0 < h -> Z t <= A -> 0 <= Z (t+h) ->
    (forall u, t <= u <= t+h -> diff Z u (dZ u)) ->
    (forall u, t <= u < t+h -> dZ u <= G) ->
    0 <= A+h*G.
Proof.
move=> hp start last dz le.
have th : t <= t+h by lra.
pose F := fun u => Z u-G*u.
have derivative u (iu : t <= u <= t+h) :=
  has_real_curve_derivative_subtract (dz _ iu) (scalar_slope_actual_derivative G u).
have down : F (t+h) <= F t.
  apply: (@aer_excess_nonincrease R t (t+h) F th
    (fun u iu => real_derivative_continuous_at (derivative _ iu)))=> u iu.
  exists (dZ u-G); split; first by rewrite subr_le0 (le _ iu).
  exact (derivative _ (introT andP (conj (andP iu).1 (ltW (andP iu).2)))).
by rewrite /F mulrDr [G*h]mulrC in down; lra.
Qed.

Local Lemma scalar (A W J C H h : R) :
    0 < h -> 0 < C -> 0 <= W -> W <= C*J -> 2*C*H*h <= 1 ->
    0 <= A+h*(2*A-J+H*h*W) ->
    W <= (2*C*(1+2*h)/h)*A.
Proof.
move=> hp cp wn wt small gain.
have p := mulr_ge0 (ltW hp) wn.
have s := ler_wpM2r p small.
have lo := ler_wpM2l (ltW hp) wt.
have hi := mulr_ge0 (mulr_ge0 (ler0n R 2) (ltW cp)) gain.
have eqn : 2*C*(A+h*(2*A-J+H*h*W)) =
    2*C*(1+2*h)*A-2*(h*(C*J))+2*C*H*h*(h*W) by ring.
rewrite eqn in hi; rewrite mul1r in s.
rewrite mulrAC ler_pdivlMr // [W*h]mulrC; lra.
Qed.

(** Source for [aer_excess_payment]: blueprint
    eq:ex:maximiser-bounds and ex:envelope. A uniform
    one-sided rate estimate for the source on this short
    interval and a weighted scalar bound at its start
    control the charge W by the mass A. *)
Theorem aer_excess_payment (t h A W D Y C H Q0 : R) (Z dZ : R -> R) :
    0 < h -> 0 < C -> 0 <= H -> 1 <= Q0 -> 2*C*H*h <= 1 ->
    0 <= W -> 0 <= Y -> W <= C*(D+Y) ->
    Z t <= A -> 0 <= Z (t+h) ->
    (forall u, t <= u <= t+h -> diff Z u (dZ u)) ->
    (forall u, t <= u < t+h -> dZ u <= 2*A-(D+Q0*Y)+H*(u-t)*W) ->
    W <= (2*C*(1+2*h)/h)*A.
Proof.
move=> hp cp hn q1 small wn yn wt start last dz rate.
have le := ler_peMl yn q1.
have cost := le_trans wt (ler_wpM2l (ltW cp) (lerD (lexx D) le)).
apply: (scalar hp cp wn cost small).
apply: (aer_excess_source_drop hp start last dz)=> u iu.
apply: (le_trans (rate _ iu)).
rewrite lerD2l.
apply: (ler_wpM2r wn); apply: (ler_wpM2l hn).
by move/andP: iu=> [_ hi]; lra.
Qed.
End ExcessPayment.
