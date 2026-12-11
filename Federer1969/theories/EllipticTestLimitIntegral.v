(** Federer (1969), 5.2.2, p. 533. Compact-uniform limits
    have the distribution given by their test integrals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureIntegralUP MeasurableFunctionUP
  RealMetricBackground ExtendedRealOrderLimit JensenLimitTopology
  RealScalarOrderLimits RealDominatedIntegralLimit
  SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_test_integral_limit]: Federer 5.2.2,
    p. 533, the limit function gives the original distribution.
    The integrable majorant is a bound on the compact support
    multiplied by the absolute value of the test. *)
Lemma elliptic_test_integral_limit (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (f : nat -> X -> real_line_metric R) (g : X -> real_line_metric R)
    (phi : X -> R) (M : R) (a : nat -> real_line_metric R) (b : real_line_metric R) :
  0 <= M ->
  summable_real_functions mu (fun x => `|phi x|) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => g x*phi x)) ->
  (forall i x, phi x != 0 -> `|f i x| <= M) ->
  (forall x, phi x != 0 -> (fun i => f i x) @ \oo --> g x) ->
  (forall i, is_measure_integral mu (real_total_integrand (fun x => f i x*phi x)) (a i)%:E) ->
  a @ \oo --> b ->
  is_measure_integral mu (real_total_integrand (fun x => g x*phi x)) b%:E.
Proof.
move=> hM [A hA] hMeas hBound hConv hI hLimit.
apply: (@real_dominated_integral_limit R X mu hm
  (fun i x => f i x*phi x) (fun x => g x*phi x) (fun x => M*`|phi x|) a b
  _ hMeas _ _ hI (real_metric_extended_order_limit hLimit)).
- exists (M*A); exact: (@real_total_integral_scale R X mu hm (fun x => `|phi x|) A M hA).
- move=> i x; rewrite normrM.
  case: (eqVneq (phi x) 0)=> [->|hphi]; first by rewrite normr0 !mulr0.
  exact: (ler_wpM2r (normr_ge0 _) (hBound i x hphi)).
- move=> x; case: (eqVneq (phi x) 0)=> [->|hphi].
  + rewrite mulr0; have -> : (fun i => (f i x*0)%:E) = (fun _ : nat => (0 : R)%:E).
      by apply: funext=> i; rewrite mulr0.
    exact: real_constant_order_limit.
  + have h := @real_scalar_order_limit R (fun i => f i x) (g x) (phi x)
      (real_metric_extended_order_limit (hConv x hphi)).
    have he : (fun i => (phi x*f i x)%:E) = (fun i => (f i x*phi x)%:E).
      by apply: funext=> i; rewrite mulrC.
    by rewrite he mulrC in h.
Qed.
