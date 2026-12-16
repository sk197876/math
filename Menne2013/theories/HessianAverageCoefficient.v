(** Menne (2013), Lemma 3.6, p. 725. Integrate the Hessian as a
    symmetric two-form on the segment between the translated
    gradients. The average retains its distance from the reference form. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP RealMetricBackground SymmetricForms SymmetricOperatorNorm
  EllipticTwoForm EllipticSystemForms EllipticIntegrationByParts WhitneyFormBridge TensorUP Bilinear
  LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianAverageCoefficient.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation A := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation T := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation mu := (measure_restrict L I).
Local Notation hm := (measure_restrict_is_measure hL I).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Meas f := (is_measure_measurable_function mu (real_total_integrand f)).
Variable K : R -> A.
Variable M : R.
Hypotheses (hM : forall t, (op (K t) <= M%:E)%E)
  (hMeasure : forall v w, Meas (fun t => elliptic_form_value (K t) v w)).

Local Lemma segment_constant_integral d : Int (fun _ : T => d) d.
Proof.
have hMass : mu setT = 1%:E by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 // subr0.
have h := @finite_measure_constant_integral R T mu hm 1 d hMass.
rewrite mulr1 in h.
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite real_total_integrand_graph.
Qed.

Theorem menne_3_6_average_near_identity_form :
  exists B : A,
    (forall s : 2.-tuple H, Int (fun t => K t s) (B s)) /\
    forall (A0 : A) delta, (forall t, (op (K t-A0)%R <= delta%:E)%E) -> (op (B-A0)%R <= delta%:E)%E.
Proof.
pose F (v w : H) (t : T) := elliptic_form_value (K t) v w.
have hI v w : exists a : R, Int (F v w) a.
  pose d := M*N v*N w.
  have hBound t : `|F v w t| <= d := @elliptic_form_value_bound R H N hN (K t) M (hM t) v w.
  have [a [ha _]] := @real_total_dominated_integral R T mu hm _ _ _
    (hMeasure v w) (segment_constant_integral d) hBound.
  by exists a.
have [a ha] := choice (fun p : H*H => hI p.1 p.2).
pose B2 (v w : H) := a (v,w).
have hA v w : Int (F v w) (B2 v w) := ha (v,w).
have hSym v w : B2 v w=B2 w v.
  have e : F v w = F w v by apply: funext=> t; exact: (elliptic_form_symmetric_bilinear (K t)).2.
  have h := hA v w; rewrite e in h.
  exact: EFin_inj (measure_integral_unique h (hA w v)).
have hLin w : linear (fun v => (B2 v w : R^o)).
  move=> c v z.
  have h := real_total_integral_add hm (real_total_integral_scale hm c (hA v w)) (hA z w).
  have e : F (c*:v+z) w = fun t => c*F v w t+F z w t.
    apply: funext=> t; rewrite /F.
    by rewrite (bilDl (elliptic_form_symmetric_bilinear (K t)).1)
      (bilZl (elliptic_form_symmetric_bilinear (K t)).1).
  have h' := hA (c*:v+z) w; rewrite e in h'.
  exact: EFin_inj (measure_integral_unique h' h).
have hRight v : linear (fun w => (B2 v w : R^o)).
  move=> c x y; rewrite (hSym v (c*:x+y)) (hSym v x) (hSym v y).
  exact: hLin.
have [B eB] := elliptic_two_form_exists (conj (conj hLin hRight) hSym).
have hInt s : Int (fun t => K t s) (B s).
  case/tupleP: s=> x s; case/tupleP: s=> y s; rewrite (tuple0 s).
  change (Int (F x y) (elliptic_form_value B x y)).
  by rewrite eB; exact: hA.
exists B; split; first exact hInt.
move=> A0 delta hClose.
apply/symmetric_operator_norm_bound=> s hs.
rewrite sform_subE.
have hD := @real_total_integral_subtract R T mu hm _ _ _ _ (hInt s) (segment_constant_integral (A0 s)).
have hBound t : `|K t s-A0 s| <= delta.
  rewrite -sform_subE -lee_fin.
  exact: le_trans (symmetric_operator_norm_upper hN.1 NS (K t-A0)%R hs) (hClose t).
have [b [hb hB]] := @real_total_dominated_integral R T mu hm _ _ _
  hD.1 (segment_constant_integral delta) hBound.
rewrite (EFin_inj (measure_integral_unique hD hb)).
exact hB.
Qed.
End HessianAverageCoefficient.
