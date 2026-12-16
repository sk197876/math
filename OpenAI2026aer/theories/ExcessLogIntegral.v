(** OpenAI (2026), Lemma 5.2. The accumulated source in logarithmic time. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP MeasureSubsetIntegral LebesgueScalarMeasure.
From OpenAI2026aer Require Import InwardCalculus ContactInterval ContactPrimitive
  ContactPotential ContactTransfer.

From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import RadialDifferentiation NearHitMargin NearHitCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section ExcessLogIntegral.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation int a b f v := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v%:E).

(** Source for [aer_excess_exp_derivative]: blueprint ex:new-path. *)
Lemma aer_excess_exp_derivative t : D E t (E t).
Proof.
have d := aer_inward_exponential_derivative 1 t.
have eqn : (fun u => E (1*u)) = E by apply: funext=> u; rewrite mul1r.
by rewrite eqn !mul1r in d.
Qed.

(** Source for [aer_excess_log_derivative]: blueprint ex:new-path. *)
Lemma aer_excess_log_derivative (f : R -> R) t d :
    D f (E t) (d/E t) -> D (fun u => f (E u)) t d.
Proof.
move=> df.
have h := real_curve_derivative_compose (aer_excess_exp_derivative t) df.
by rewrite mulrC divfK ?(gt_eqF (real_exponential_positive laws _)) in h.
Qed.

(** Source for [aer_excess_log_rate]: blueprint eq:ex:derivatives.
    The second derivative uses a single derivative of the
    Gaussian average at the current scale. *)
Lemma aer_excess_log_rate (f : R -> R) t d :
    D f (E t) d -> D (fun u => E u^+2*f (E u)) t
      (2*(E t^+2*f (E t)) + E t^+2*(E t*d)).
Proof.
move=> df.
have g := aer_excess_exp_derivative t.
have h := real_curve_derivative_product (real_curve_derivative_product g g)
  (real_curve_derivative_compose g df).
have eqn : (E t*E t+E t*E t)*f (E t) + E t*E t*(E t*d)
    = 2*(E t^+2*f (E t)) + E t^+2*(E t*d) by ring.
have same : (fun u => E u^+2*f (E u)) = (fun u => E u*E u*f (E u)).
  by apply: funext=> u; rewrite expr2.
by rewrite eqn in h; rewrite same.
Qed.

Variables (P S V H : R -> R) (s rho e d : R).
Local Notation path := (fun t => L s <= t <= L rho).
Local Notation Z1 := (fun t => E t^+2*(S (E t)-H (E t))).

(** Source for [aer_excess_log_integral]: blueprint
    eq:ex:path-variables and eq:ex:bank. The derivative
    is two-sided at both endpoints. *)
Theorem aer_excess_log_integral :
    0 < s -> s <= rho -> 0 <= e -> e/2*V s <= P s ->
    (forall t, s <= t <= rho ->
      [ /\ d <= V t, 0 <= H t <= e/4*V t & `|P t-S t| <= e/4*d ]) ->
    (forall t, 0 < t -> exists a, D S t a) ->
    (forall t, 0 < t -> exists a, D H t a) ->
    (forall t, s <= t <= rho -> exists z, 0 <= z /\
      int s t (fun r => r*(P r-e/2*V r)) z) ->
    exists Z : R -> R, 0 <= S s /\ 0 <= Z1 (L s) /\ Z (L s) = 0 /\
      forall t, path t -> [ /\ D Z t (Z1 t), 0 <= Z t &
        int s (E t) (fun u => u*(S u-H u)) (Z t) ].
Proof.
move=> sp sr ep sign data ds dh cumulative.
have rp := lt_le_trans sp sr.
have [first pos [G [cg eqn]] kept] := @aer_near_hit_margin R P S V H s rho e d
  0 sp sr ep (lexx _) (ltac:(by rewrite add0r)) data ds dh cumulative.
have [U [start all]] := @aer_near_hit_cumulative R s rho
  (fun t => t*(S t-H t)) G sp cg eqn kept.
exists (fun t => U (E t)); split=> //.
split; first by rewrite (real_exponential_logarithm laws sp) mulr_ge0
  ?sqr_ge0 ?subr_ge0 //; rewrite add0r in first.
split; first by rewrite (real_exponential_logarithm laws sp).
move=> t it.
have iv : s <= E t <= rho.
  by rewrite -[s](real_exponential_logarithm laws sp)
    -[rho](real_exponential_logarithm laws rp) !real_exponential_order.
have [du hi iv0] := all _ iv.
split=> //.
have der := real_curve_derivative_compose (aer_excess_exp_derivative t) du.
by rewrite mulrA -expr2 in der.
Qed.
End ExcessLogIntegral.
