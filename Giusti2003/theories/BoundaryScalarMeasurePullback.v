(** Giusti (2003), section 8.5 and Theorem 10.3. The
    measure-preserving changes of coordinates retain both the
    signed integral and the quadratic norm of a scalar field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  MeasurePushforward PushforwardMeasurabilityTransfer RadonWeightedPushforwardIntegral
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableGraphEquivalence
  ExtendedRealOrderTopology SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower RealPowerNaturalHausdorff SobolevSquareIntegral.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScalarMeasurePullback.
Variable R : realType.
Variables (X Y : choiceType) (phi : X -> Y).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hm : is_measure mu) (hn : is_measure nu) (hPhi : injective phi)
  (hMeasure : measure_pushforward phi mu = nu).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation LP gamma f := (total_scalar_lp gamma (2:R)%:E f).
Local Notation N gamma f := (finite_total_scalar_lp_norm gamma (2:R)%:E f).
Local Notation J gamma F a := (is_measure_integral gamma (real_total_integrand F) a).

Lemma giusti_8_5_scalar_measure_pullback_integral (f : Y -> R) a :
  J nu f a -> J mu (fun x => f (phi x)) a.
Proof.
move=> h.
have hTarget : is_measure_measurable_function (measure_pushforward phi mu) (real_total_integrand f)
  by rewrite hMeasure; exact: h.1.
have hGraph := @measurable_function_pushforward_precompose R X Y (extended_real_line R)
  phi mu (real_total_integrand f) hPhi hTarget.
have hComp : is_measure_measurable_function mu (real_total_integrand (fun x => f (phi x))).
  apply: (@measurable_function_graph_equivalent R X (extended_real_line R) mu _ _ _ hGraph)=> x z.
  change (partial_function_graph (real_total_integrand f) (phi x) z <->
    partial_function_graph (real_total_integrand (fun y => f (phi y))) x z).
  by rewrite !real_total_integrand_graph.
have hIff := @real_total_pushforward_integral_iff R X Y mu hm phi f hComp a.
by rewrite hMeasure in hIff; exact: hIff.2 h.
Qed.

Theorem giusti_8_5_scalar_measure_pullback_ltwo (f : Y -> R) :
  LP nu f -> LP mu (fun x => f (phi x)) /\ N mu (fun x => f (phi x)) = N nu f.
Proof.
move=> hf.
have [hI h0] := @giusti_10_3_scalar_lp_quadratic_moment R Y nu hn f hf.
pose a := (N nu f)^+2.
have hd : 0 <= a := sqr_ge0 _.
have hi : J mu (fun x => (f (phi x))^+2) a%:E :=
  @giusti_8_5_scalar_measure_pullback_integral (fun x => (f x)^+2) a%:E hI.
have hMeas : is_measure_measurable_function mu (total_scalar_function (fun x => f (phi x))).
  have h0M : is_measure_measurable_function (measure_pushforward phi mu) (total_scalar_function f)
    by rewrite hMeasure; exact: hf.2.1.
  have hC := @measurable_function_pushforward_precompose R X Y ST phi mu (total_scalar_function f) hPhi h0M.
  apply: (@measurable_function_graph_equivalent R X ST mu _ _ _ hC)=> x z.
  exact: iff_refl.
have eS : (fun x => real_power (Num.norm (f (phi x))) 2) = fun x => (f (phi x))^+2.
  by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
have hiP : J mu (fun x => real_power (Num.norm (f (phi x))) 2) a%:E by rewrite eS.
have [hLp hN] := @gt_scalar_lp_of_power R X mu hm 2 (fun x => f (phi x)) a ltac:(by rewrite ler1n) hd hMeas hiP.
split=> //.
by rewrite hN sobolev_square_root_power // /a sqrtr_sqr ger0_norm.
Qed.
End BoundaryScalarMeasurePullback.
