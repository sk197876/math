(** Giusti (2003), section 8.4, p. 274, and Theorem 10.3, p. 352.
    Pass the coefficient term of the weak equation through quadratic
    mean convergence of the test gradients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness Bilinear SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticPartialEnergy
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureLpNormUP MeasureLpNorm
  SummableRealFunctionUP SummableRealArithmetic EllipticL2 EllipticL2SquaredIntegral
  ExtendedPositivePower ExtendedPositivePowerOrder RealPowerNaturalHausdorff
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryEnergyPassage.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation hN := (inner_norm_real_norm hDot).
Local Notation V := (inner_metric_space hDot).
Local Notation W := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Pw f := (partial_function_total (f : X -> W)).
Local Notation Pv f := (partial_function_total (f : X -> V)).
Local Notation Lim z b := (extended_order_limit (fun j => (z j)%:E) (b%:E)).

Lemma giusti_quadratic_mean_norm (f : X -> H) a :
  0 <= a -> is_measure_measurable_function mu (Pv f) ->
  It (fun x => (N (f x))^+2) a ->
  measure_lp_norm mu N 2 (Pw f) = (Num.sqrt a)%:E.
Proof.
move=> ha hF hA.
pose L := elliptic_l2_norm mu (Pv f).
have hL := elliptic_l2_norm_nonnegative hMu hF.
have hI := elliptic_total_l2_squared_integral hMu hF.
have e := measure_integral_unique hI hA.
have hRoot : (0 <= (Num.sqrt a)%:E)%E := lee_tofin (sqrtr_ge0 a).
have hTwo : (0 < (2:R)) by rewrite ltr0n.
have eRoot : extended_positive_power ((Num.sqrt a)%:E) 2 = a%:E.
  by rewrite /extended_positive_power real_power_natural_exponent ?sqrtr_ge0 // sqr_sqrtr.
have eL : L = (Num.sqrt a)%:E.
  apply/eqP; rewrite eq_le.
  rewrite -(@extended_positive_power_order_embedding R L _ 2 hL hRoot hTwo).
  rewrite -(@extended_positive_power_order_embedding R _ L 2 hRoot hL hTwo).
  by rewrite e eRoot !lexx.
exact eL.
Qed.

Variable A : X -> S_m H R^o 2.
Variable M : R.
Hypothesis hM : 0 < M.
Hypothesis hCoeff : forall x,
  (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R) (A x) <= M%:E)%E.
Local Notation Pair f g := (fun x => elliptic_form_value (A x) (f x) (g x)).
Local Notation Energy f g := (elliptic_partial_energy_integrand A (Pw f) (Pw g)).

Local Lemma giusti_partial_energy_total (f g : X -> H) x z :
  partial_function_graph (Energy f g) x z <->
  partial_function_graph (real_total_integrand (Pair f g)) x z.
Proof.
rewrite elliptic_partial_energy_integrand_graph real_total_integrand_graph.
split.
- move=> [a [b [ha [hb hZ]]]].
  change (f x = a) in ha; change (g x = b) in hb.
  by rewrite ha hb.
by move=> h; exists (f x), (g x).
Qed.

Theorem giusti_10_3_weak_energy_passage (u v : X -> H)
    (v_j : nat -> X -> H) (s t : R) (a c : nat -> R) :
  is_measure_measurable_function mu (Pw u) ->
  is_measure_measurable_function mu (Pw v) ->
  is_measure_measurable_function mu (Energy u v) ->
  measure_lp_norm mu N 2 (Pw u) = s%:E ->
  measure_lp_norm mu N 2 (Pw v) = t%:E ->
  (forall j, is_measure_measurable_function mu (Pv (fun x => v_j j x-v x))) ->
  (forall j, is_measure_measurable_function mu (Energy u (fun x => v_j j x-v x))) ->
  (forall j, 0 <= a j /\ It (fun x => (N (v_j j x-v x))^+2) (a j)) ->
  Lim a 0 ->
  (forall j, It (Pair u (v_j j)) (c j)) ->
  exists b : R, It (Pair u v) b /\ Lim c b.
Proof.
move=> hu hv hUV hs ht hDiff hPair hA hZero hc.
have [b [hb _]] := @elliptic_partial_energy_l2_bound R X H N hN mu hMu A
  (Pw u) (Pw v) M hM hCoeff hu hv hUV s t hs ht.
have hB := @measure_integral_graph_equivalent R X mu _ _ _ (giusti_partial_energy_total u v) hb.
exists b; split=> //.
have hErr j : `|c j-b| <= (M*s)*Num.sqrt (a j).
  pose d x := v_j j x-v x.
  have hd := @giusti_quadratic_mean_norm d (a j) (hA j).1 (hDiff j) (hA j).2.
  have hDM := @elliptic_inner_norm_measurable R X mu H dot hDot (Pv d) hMu (hDiff j).
  have [q [hq hQ]] := @elliptic_partial_energy_l2_bound R X H N hN mu hMu A
    (Pw u) (Pw d) M hM hCoeff hu hDM (hPair j) s _ hs hd.
  have hI := @measure_integral_graph_equivalent R X mu _ _ _ (giusti_partial_energy_total u d) hq.
  have hdI := real_total_integral_subtract hMu (hc j) hB.
  have eD : (fun x => Pair u (v_j j) x-Pair u v x) = Pair u d.
    apply: funext=> x; rewrite /d.
    by rewrite (bilBr (elliptic_form_symmetric_bilinear (A x)).1).
  rewrite eD in hdI.
  by rewrite (EFin_inj (measure_integral_unique hdI hI)).
apply: real_integral_error_comparison_limit hErr _.
have hRoot : Lim (fun j => Num.sqrt (a j)) 0.
  apply: real_error_extended_order_limit=> epsilon hE.
  have hE2 : 0 < epsilon^+2 by rewrite exprn_gt0.
  have [J hJ] := @extended_finite_order_limit_error R a 0 _ hZero hE2.
  exists J=> j hj.
  have h := hJ j hj.
  rewrite subr0 (ger0_norm (hA j).1) in h.
  rewrite subr0 (ger0_norm (sqrtr_ge0 _)) -(ltr_sqr (sqrtr_ge0 _) (ltW hE)).
  by rewrite sqr_sqrtr ?(hA j).1.
by move: (real_scalar_order_limit (M*s) hRoot); rewrite mulr0.
Qed.
End BoundaryEnergyPassage.
