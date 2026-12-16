(** Menne (2013), proof of Theorem 3.4, p. 724. The
    L1 value of the homogeneous remainder is bounded by the
    L1 values of the original field and the Dirichlet correction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric NormMetric NormMetricScaleContinuity
  HilbertFormCompactness RealNormUP RealMetricBackground LinearBasis FiniteNormMetricPolish
  EllipticL2 MeasurableNormedFunctionUP MeasurableNormSuperlevels MeasurableTotalBasic MeasurableRealEmbedding
  BorelFunctionBasic MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableGraphEquivalence PartialFunctionBasic
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability.
From Giusti2003 Require Import BoundaryMeasurableScalarProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorLoneDifference.
Variables (R : realType) (X : choiceType) (Y : lmodType R).
Variable dot : Y -> Y -> R.
Hypothesis hY : is_inner_product dot.
Local Notation N := (inner_norm hY).
Local Notation hN := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hY).
Local Notation E := (real_norm_metric_space hN).
Variables (n : nat) (e : 'I_n -> Y).
Hypothesis hBase : is_basis e.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : X -> T))).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem menne_3_4_value_lone_difference (u v : X -> T) a b :
  M u -> M v -> I (fun x => N (u x)) a -> I (fun x => N (v x)) b ->
  exists c, I (fun x => N (u x-v x)) c /\ c <= a+b.
Proof.
move=> hu hv ha hb.
pose w x := u x-v x.
have hSep := @finite_norm_metric_separable R Y N hN n e hBase.
have hw : M w.
  have hConst := @measurable_total_constant R X (real_norm_metric_space (@scalar_absolute_value_norm R))
    mu hm (-1).
  have hvNeg := @giusti_10_1_measurable_scalar_product R X Y dot hY mu hm hSep (fun _ => -1) v hConst hv.
  have eW : w=(fun x => u x+(-1)*:v x) by apply: funext=> x; rewrite /w scaleN1r.
  rewrite eW.
  exact: (@giusti_10_1_measurable_field_sum R X Y dot hY mu hm hSep u _ hu hvNeg).
have hwE := @elliptic_inner_norm_measurable R X mu Y dot hY _ hm hw.
have hL := @measurable_norm_function R X Y N hN mu hm (partial_function_total (w : X -> E)) hwE.
have hLm : is_measure_measurable_function mu
    (partial_function_total (fun x => (N (w x) : real_line_metric R))).
  apply: (measurable_function_graph_equivalent _ hL)=> x z.
  change ((exists v : E, w x=v /\ N v=z) <-> N (w x)=z).
  by split; [move=> [z0 [<- hz0]]|move=> e0; exists (w x : E)].
have hL0 : is_measure_measurable_function mu (real_total_integrand (fun x => N (w x))).
  have h := @measurable_total_real_embedding R X mu hm (fun x => N (w x)) hLm.
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have hSum := @real_total_integral_add R X mu hm _ _ _ _ ha hb.
have hBound x : `|N (w x)| <= N (u x)+N (v x).
  have h := real_seminorm_triangle hN.1 (u x) (-v x).
  by rewrite (ger0_norm (inner_norm_nonnegative hY _)) (real_seminorm_negate hN.1) in h *.
have [c [hc hC]] := @real_total_dominated_integral R X mu hm _ _ _ hL0 hSum hBound.
exists c; split; first exact hc.
exact: le_trans (ler_norm c) hC.
Qed.
End InteriorLoneDifference.
