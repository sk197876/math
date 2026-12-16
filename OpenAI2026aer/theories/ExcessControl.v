(** OpenAI (2026), Lemma 5.2.
    Dilation estimates from a future maximiser of the charge. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import RadialDifferentiation ExcessMaximum ExcessFuture.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessControl.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a b K h : R) (A : line -> line).
Local Notation path t := (a <= t <= b).
Local Notation factor t v := (E (K*(t-v))).
Local Notation endp t := (factor t b * h).
Local Notation F := (fun t => E (-K*t)*A t).
Local Notation c := (E (-K*b)*h).

Variables (T C : R) (I W : line -> line).
Local Notation floor t := (E (2*t-T/2)).
Local Notation cost := (fun (t v : R) => factor t v * W v).
Local Notation growth :=
  (fun t : R => forall v, t <= v <= b -> W v <= E (K*(v-t))*W t).
Hypotheses (env : aer_excess_envelope a b K h A I)
  (k2 : 2 <= K) (hp : 0 < h) (c1 : 1 <= C)
  (cw : forall t, path t -> {for t, continuous W}).

(** Source for [aer_excess_controlled_maximum]: blueprint
    eq:ex:maximiser-bounds. A maximiser of the future charge
    automatically satisfies the dilation bounds for all
    larger scales. *)
Lemma aer_excess_controlled_maximum t :
    path t -> exists v, [ /\ t <= v <= b,
      (forall u, t <= u <= b -> cost t u <= cost t v) & growth v ].
Proof.
move=> it; have [at0 tb] := andP it.
have cont u (iu : t <= u <= b) :
    {for u, continuous (fun z : line => (cost t z : line))}.
  have cc : {for u, continuous (fun z : line => (E (-K*z):line))} :=
    real_derivative_continuous_at (aer_inward_exponential_derivative (-K) u).
  have eqn : (fun z : line => (cost t z : line)) =
      (fun z : line => (E (K*t)*E (-K*z)*W z : line)).
    by apply: funext=> z; rewrite -(real_exponential_add laws) mulNr mulrBr.
  rewrite eqn; apply: cvgM.
  - by apply: cvgM; [exact: cvg_cst|exact cc].
  exact (@cw _ (introT andP (conj (le_trans at0 (andP iu).1) (andP iu).2))).
have [v [iv top]] := @aer_excess_maximum R t b (fun u => cost t u) tb cont.
exists v; split=> // u iu.
have it0 := introT andP (conj (le_trans (andP iv).1 (andP iu).1) (andP iu).2).
rewrite -(ler_pM2l (real_exponential_positive laws (K*(t-u)))) [leRHS]mulrA
  -(real_exponential_add laws).
have -> : K*(t-u)+K*(u-v) = K*(t-v) by ring.
exact (top _ it0).
Qed.

(** Source for [aer_excess_maximum_size]: blueprint
    eq:ex:maximiser-bounds. The lower benchmark
    exp(2t-T/2) is preserved when the charge is moved
    to a maximising scale. *)
Lemma aer_excess_maximum_size t v :
    t <= v -> floor t <= cost t v -> floor v <= W v.
Proof.
move=> tv large.
rewrite -(ler_pM2l (real_exponential_positive laws (K*(t-v)))).
apply: (le_trans _ large).
rewrite -(real_exponential_add laws) real_exponential_order.
have neg : t-v <= 0 by rewrite subr_le0.
have le := ler_wnM2r neg k2.
by lra.
Qed.

Hypothesis local0 : forall t, path t -> floor t <= W t -> growth t -> W t <= C*A t.

(** Source for [aer_excess_dilations]: blueprint eq:ex:dilations.
    At the threshold the charge supplies the benchmark.
    On the subsequent path the envelope supplies it instead. *)
Theorem aer_excess_dilations t :
    path t -> (floor t <= W t \/ floor t <= I t) ->
    forall u, t <= u <= b -> W u <= E (K*(u-t))*(C*I t).
Proof.
move=> it large u iu.
have [v [iv top gv]] := aer_excess_controlled_maximum it.
suffices le : cost t v <= C*I t.
  rewrite -(ler_pM2l (real_exponential_positive laws (K*(t-u)))) [leRHS]mulrA
    -(real_exponential_add laws).
  have -> : K*(t-u)+K*(u-t) = 0 by ring.
  by rewrite (real_exponential_zero laws) mul1r; exact (le_trans (top _ iu) le).
case: (leP (cost t v) (I t))=> below.
- exact (le_trans below (ler_peMl (ltW (aer_excess_envelope_positive env hp it)) c1)).
have major : floor t <= cost t v.
  case: large=> [base|hi]; last exact (le_trans hi (ltW below)).
  have bd := top t (introT andP (conj (lexx _) (andP it).2)).
  rewrite subrr mulr0 (real_exponential_zero laws) mul1r in bd.
  exact (le_trans base bd).
have loc := aer_excess_maximum_size (andP iv).1 major.
have pv := introT andP (conj (le_trans (andP it).1 (andP iv).1) (andP iv).2).
have paid := @local0 _ pv loc gv.
apply: (le_trans (ler_wpM2l (ltW (real_exponential_positive laws _)) paid)).
rewrite mulrCA.
exact (ler_wpM2l (le_trans ler01 c1) (aer_excess_later env it iv)).
Qed.
End ExcessControl.
