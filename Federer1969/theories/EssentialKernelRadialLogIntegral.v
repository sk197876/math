(** Federer (1969), 5.2.7, p. 542: finiteness of the printed
    radial integral containing the absolute logarithm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import RealNormUP NormMetric NormMetricContinuity NormClassOneUP
  NormClassOneLaws NormClassZeroTopology NormClassZeroWhole NormDifferentialLocal
  NormRegularity NormRegularityOperations NormRegularityBilinear RealMetricBackground
  ScalarNormExtendedEmbedding ScalarApproximateTargetTopology FlatExponentialAnalytic
  CovariantMeasureOpenMeasurability RealPower RealPowerSuccessor RealPowerDifferential
  RealPowerRadialIntegral RealExponentialSealed RealLogarithmDifferential EssentialKernelRadialBounds
  LebesgueScalarMeasure EuclideanLebesgueBoxes TopologicalBorel MeasureUP MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP VectorDaniellPairingMeasurability
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableRealEmbedding PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages
  SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadialLogIntegral.
Variable R:realType.
Local Notation N := (fun x:R^o=>`|x|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation X := (real_norm_metric_space hN).
Local Notation T := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (lebesgue_scalar_is_measure R).
Local Notation positive := (fun x:R^o=>is_true (0<x)).

(** Source for [kernel_positive_segment_measurable]: Federer 5.2.7,
    p. 542, the scalar radial integrands use only positive radii.
    Continuity there gives a measurable zero extension through the
    bounded radial interval, including the logarithmic endpoint. *)
Local Lemma kernel_positive_segment_measurable (F:R^o->R^o) (radius:R) :
  norm_class_zero N N positive F -> is_measure_measurable_function mu
    (real_total_integrand (fun x:R=>if (0<x<=radius) then F x else 0)).
Proof.
move=>hF.
pose g x := if (0<x<=radius) then F x else 0.
pose A : set T := [set x|0<x /\ x<=radius].
have hId : continuous (fun x:T=>(x:T)) by move=>x; exact:cvg_id.
have hOpen := @real_strict_upper_level_open R T (fun x:T=>x) 0 hId.
have hClosed := @real_closed_lower_level_closed R T (fun x:T=>x) radius hId.
have hMeasA := @measure_measurable_intersection R R mu hm _ _
  (@lebesgue_scalar_borel_measurable R _ (open_borel_set hOpen))
  (@lebesgue_scalar_borel_measurable R _ (closed_borel_set hClosed)).
have hProof : is_measure_measurable_function mu (partial_function_total (fun x:R=>(g x:T))).
  constructor; first by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
  move=>O hO.
  pose W : set X := [set x|positive x /\ O (F x)].
  have hPos := @norm_class_zero_domain_open R R^o R^o N N hN positive F hF.
  have hW : @open X W.
    rewrite openE=>x [hx hFx].
    have hNearA : nbhs (x:X) (positive:X->Prop) by move:hPos; rewrite openE; exact: (fun h=>h x hx).
    have hNearO : nbhs (F x:T) O by move:hO; rewrite openE; exact: (fun h=>h _ hFx).
    have hCont := @norm_class_zero_continuous_at R R^o R^o N N hN hN positive F x hF hx.
    have hContT := continuous_comp hCont (@scalar_norm_real_identity_continuous R (F x)).
    exact: filterI hNearA (hContT O hNearO).
  have hW' : @open T W := (@continuousP T X (fun x:T=>(x:X))).1
    (@real_scalar_norm_identity_continuous R) W hW.
  have hAW := @measure_measurable_intersection R R mu hm A W hMeasA
    (@lebesgue_scalar_borel_measurable R _ (open_borel_set hW')).
  rewrite partial_function_total_preimage.
  case:(pselect (O 0))=>hZero.
  - have hEq : [set x:T|O (g x)] = (A `&` W) `|` ~` A.
      apply: funext=>x; apply: propext.
      change (O (g x) <-> (A x /\ W x) \/ ~A x).
      rewrite /g; split.
      + case hX:(0<x<=radius)=>hFx.
        * have hU : A x := andP hX.
          left; split; first exact hU.
          change ((0<x) /\ O (F x)).
          by split; [exact: hU.1|exact hFx].
        * right=>hAx.
          have hB : 0<x<=radius := introT andP hAx.
          by rewrite hB in hX.
      + move=>[[hAx [_ hFx]]|hNo].
        * by rewrite (introT andP hAx).
        * case: ifP=>//hX; by exfalso; exact: hNo (andP hX).
    change (measure_measurable mu [set x:T|O (g x)]).
    rewrite hEq.
    exact: (@measure_measurable_union R R mu hm _ _ hAW (measure_measurable_complement hMeasA)).
  - have hEq : [set x:T|O (g x)] = A `&` W.
      apply: funext=>x; apply: propext.
      change (O (g x) <-> A x /\ W x).
      rewrite /g; split.
      + case hX:(0<x<=radius)=>hFx; last by exfalso; exact: hZero hFx.
        have hU:A x := andP hX.
        split; first exact hU.
        change ((0<x) /\ O (F x)).
        by split; [exact: hU.1|exact hFx].
      + by move=>[hA [_ hFx]]; rewrite (introT andP hA).
    change (measure_measurable mu [set x:T|O (g x)]).
    by rewrite hEq.
have hB := @measurable_total_real_embedding R R mu hm g hProof.
apply: (measurable_function_graph_equivalent _ hB)=>x y.
rewrite real_total_integrand_graph.
change ((g x)%:E=y <-> (g x)%:E=y); reflexivity.
Qed.

(** Source for [kernel_radial_log_integrand]: Federer 5.2.7, p. 542,
    the right side of the displayed polar inequality, including the
    radial Jacobian and the two sphere-integral coefficients. *)
Definition kernel_radial_log_integrand (p radius beta gamma x:R) : R :=
  if (0<x<=radius) then real_power x (p-1)*(beta*`|RealExponential.logarithm x|+gamma) else 0.

(** Source for [essential_kernel_radial_log_integral]: Federer 5.2.7,
    p. 542, the final strict finiteness in the displayed estimate.
    Use the bounded interval and absorb the logarithm in two powers
    whose radial degrees remain positive. *)
Theorem essential_kernel_radial_log_integral (p radius beta gamma:R) :
  0<p -> 0<radius -> exists b:R, is_measure_integral mu
    (real_total_integrand (kernel_radial_log_integrand p radius beta gamma)) b%:E.
Proof.
move=>hp hr.
have hLogD x (hx:positive x) := @norm_differential_restrict R R^o R^o N N setT positive
  (@RealExponential.logarithm R) x (real_logarithm_linear_term x)
  (fun _ _=>Logic.I) (@scalar_positive_domain_interior R x hx) (@real_logarithm_differential R x hx).
have hPowD x (hx:positive x) := @norm_differential_restrict R R^o R^o N N setT positive
  (fun y=>real_power y (p-1)) x (real_power_linear_term (p-1) x)
  (fun _ _=>Logic.I) (@scalar_positive_domain_interior R x hx) (@real_power_differential R (p-1) x hx).
have hLog := @norm_everywhere_differentiable_class_zero R R^o R^o N N hN positive _ _ hLogD.
have hPow := @norm_everywhere_differentiable_class_zero R R^o R^o N N hN positive _ _ hPowD.
have hAbs : continuous (fun x:X=>(`|x| : X)).
  move=>x; exact: continuous_comp (@real_norm_metric_norm_continuous R R^o N hN x)
    (@real_scalar_norm_identity_continuous R (`|x| : T)).
have hAbs0 := @norm_continuous_whole_class_zero R R^o R^o N N hN hN (fun x=>`|x|) hAbs.
have hLogClass := (norm_class_zeroP hN hN positive _).2 hLog.
have hAbsClass := (norm_class_zeroP hN hN setT _).2 hAbs0.
have hLogAbs := norm_class_compose_on (fun _ _=>Logic.I) hLogClass hAbsClass.
have hConst := @norm_class_constant R R^o R^o N N hN hN positive gamma 0%N
  (fun x hx=>@scalar_positive_domain_interior R x hx).
have hSum := norm_class_add (norm_class_scale beta hLogAbs) hConst.
have hProduct := norm_class_scalar_product ( (norm_class_zeroP hN hN positive _).2 hPow) hSum.
have hF := kernel_positive_segment_measurable radius (norm_class_continuous hProduct).
pose J := kernel_radial_log_integrand p radius beta gamma.
have hMeas : is_measure_measurable_function mu (real_total_integrand J) := hF.
pose e := p/2.
have he : 0<e by rewrite /e divr_gt0 // ltr0n.
have hlo : 0<p-e by rewrite /e; lra.
have hhi : 0<p+e by lra.
pose L := positive_radius_power (p-e) radius.
pose U := positive_radius_power (p+e) radius.
pose Z := positive_radius_power p radius.
pose H x := (`|beta|/e)*(L x+U x)+`|gamma|*Z x.
have hI1 := real_total_integral_add hm (@positive_radius_power_integral R (p-e) radius hlo hr)
  (@positive_radius_power_integral R (p+e) radius hhi hr).
have hI2 := @real_total_integral_scale R R mu hm _ _ (`|beta|/e) hI1.
have hI3 := @real_total_integral_scale R R mu hm _ _ `|gamma| (@positive_radius_power_integral R p radius hp hr).
have hIH := real_total_integral_add hm hI2 hI3.
have hBound x : `|J x|<=H x.
  rewrite /J /kernel_radial_log_integrand /H /L /U /Z /positive_radius_power.
  case:ifP=>hX; last by rewrite normr0 addr0 !mulr0 addr0.
  have /andP [hx _] := hX.
  rewrite normrM (ger0_norm (real_power_nonnegative _ _)).
  apply: le_trans (ler_wpM2l (real_power_nonnegative x (p-1)) (ler_normD _ _)) _.
  rewrite normrM (ger0_norm (normr_ge0 (RealExponential.logarithm x))).
  have hLogB := @kernel_logarithm_two_powers_bound R x e hx he.
  have hScaled := ler_wpM2l (normr_ge0 beta) hLogB.
  apply: le_trans (ler_wpM2l (real_power_nonnegative x (p-1)) (lerD hScaled (lexx _))) _.
  have hLow : p-e-1=(p-1)+(-e) by ring.
  have hHigh : p+e-1=(p-1)+e by ring.
  have hLowPower := @real_power_add_exponents_positive R x (p-1) (-e) hx.
  have hHighPower := @real_power_add_exponents_positive R x (p-1) e hx.
  rewrite hLow hHigh hLowPower hHighPower.
  have -> : real_power x (p-1)*(`|beta|*((real_power x (-e)+real_power x e)/e)+`|gamma|) =
    (`|beta|/e)*(real_power x (p-1)*real_power x (-e)+real_power x (p-1)*real_power x e)
      +`|gamma|*real_power x (p-1) by ring.
  exact: lexx.
have [b [hb _]] := @real_total_dominated_integral R R mu hm J H _ hMeas hIH hBound.
by exists b.
Qed.
End RadialLogIntegral.
