(** Giusti (2003), section 10.2, equations (10.25) and (10.32).
    Subtraction preserves measured quadratic fields and the
    strong convergence needed for the zero-trace comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import InnerProductUP InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP VectorDaniellHypotheses
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP SummableRealArithmetic EllipticL2SquaredIntegral
  RadialHolderExtensionPolar VectorDaniellPairingMeasurability
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryActualTraceErrors.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTraceDifferenceMoment.
Variables (R : realType) (E : choiceType) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hV : is_inner_product dot.
Local Notation N := (inner_norm hV).
Local Notation G := (inner_norm_real_norm hV).
Local Notation T := (inner_metric_space hV).
Variable mu : set E -> \bar R.
Hypotheses (hm : is_measure mu) (hSep : is_separable_normed_space G).
Local Notation DD f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M f a := (DD f /\ I (fun x => (N (f x))^+2) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Lemma giusti_10_25_field_difference_moment (f g : E -> V) a b :
  M f a -> M g b -> exists d, M (fun x => f x-g x) d /\ `|d| <= 2*(a+b).
Proof.
move=> [hf ha] [hg hb].
pose u x := f x-g x.
have hu := @giusti_10_5_actual_field_difference_measurable R E V dot hV mu hm hSep f g hf hg.
have hmS := (@elliptic_total_l2_squared_integral R E mu V dot hV u hm hu).1.
have hmj := @real_total_integral_scale R E mu hm _ _ 2 (real_total_integral_add hm ha hb).
have hDom x : `|(N (u x))^+2| <= 2*((N (f x))^+2+(N (g x))^+2).
  rewrite (ger0_norm (sqr_ge0 _)).
  have h := inner_norm_triangle hV (f x) (-g x).
  rewrite inner_normN in h.
  have hPos : 0 <= N (f x)+N (g x) by rewrite addr_ge0 ?inner_norm_nonnegative.
  rewrite -(ler_sqr (inner_norm_nonnegative hV _) hPos) in h.
  apply: le_trans h _.
  have e : 2*((N (f x))^+2+(N (g x))^+2)-(N (f x)+N (g x))^+2 =
    (N (f x)-N (g x))^+2 by ring.
  by rewrite -subr_ge0 e sqr_ge0.
have [d [hd hB]] := @real_total_dominated_integral R E mu hm _ _ _ hmS hmj hDom.
by exists d.
Qed.

Theorem giusti_10_25_field_difference_limit (u v : E -> V) (u_j v_j : nat -> E -> V) (a b : nat -> R) :
  (forall j, M (fun x => u_j j x-u x) (a j)) ->
  (forall j, M (fun x => v_j j x-v x) (b j)) ->
  Lim a -> Lim b ->
  exists c : nat -> R, (forall j, M (fun x => (u_j j x-v_j j x)-(u x-v x)) (c j)) /\ Lim c.
Proof.
move=> hu hv ha hb.
have hEach j : exists c, M (fun x => (u_j j x-v_j j x)-(u x-v x)) c /\ `|c| <= 2*(a j+b j).
  have e : (fun x => (u_j j x-v_j j x)-(u x-v x))=
      (fun x => (u_j j x-u x)-(v_j j x-v x)).
    apply: funext=> x; rewrite !opprB -!addrA.
    congr (u_j j x + _).
    by rewrite [v x + -u x]addrC [v x + -v_j j x]addrC addrCA.
  have [c [[hc hI] hC]] := @giusti_10_25_field_difference_moment
    (fun x => u_j j x-u x) (fun x => v_j j x-v x) (a j) (b j) (hu j) (hv j).
  exists c; split; last exact: hC.
  split; first by rewrite e; exact: hc.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  by rewrite !real_total_integrand_graph (congr1 (fun F : E -> V => F x) e).
have [c hc] := choice hEach.
exists c; split; first by move=> j; exact: (hc j).1.
have h := @real_finite_order_limit_sum R a b 0 0 ha hb.
rewrite add0r in h.
have hAB := @real_scalar_order_limit R (fun j => a j+b j) 0 2 h.
rewrite mulr0 in hAB.
apply: (@real_integral_error_comparison_limit R c _ 0 _ hAB)=> j.
by rewrite subr0; exact: (hc j).2.
Qed.
End BoundaryTraceDifferenceMoment.
