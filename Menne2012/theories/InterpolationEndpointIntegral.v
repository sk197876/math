(** Menne (2012), Lemma 6.1 at zeta = 1. Integrate the
    finite dyadic decomposition. Each superlevel term is
    controlled by the weak bound for its preceding band. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureIntegralUP MeasureIntegralComparison
  MeasureSubsetIntegral MeasureSubsetConstantIntegral RealSubsetIntegralGraph MeasureIntegralGraphEquivalence
  PartialZeroExtension FiniteSignedRealIntegral RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic
  TotalScalarCutoff RealPower RealPowerDivision RealPowerContinuity.
From Menne2012 Require Import InterpolationEndpointSummation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (u : X -> R) (q a C G area : R) (j : nat).
Variables (mass cost : 'I_j -> R).
Local Notation level n := (a*(2:R)^+n).
Local Notation E i := [set x | level i.+1 < u x].
Local Notation p x := (real_power x q).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem menne_6_1_endpoint_integral_bound (w : R) :
  is_measure mu -> 0 < a -> 1 <= q -> 0 <= C -> 0 <= G -> mu setT = area%:E ->
  (forall x, 0 <= u x <= level j.+1) ->
  (forall i : 'I_j, measure_measurable mu (E i) /\ mu (E i) = (mass i)%:E /\ 0 <= cost i) ->
  (forall i : 'I_j, level i*real_power (mass i) q^-1 <= C*cost i) -> \sum_i cost i <= G ->
  Int (fun x => p (u x)) w -> w <= p (level 1%N)*area+p (4*C*G).
Proof.
move=> measure_mu a0 q1 C0 G0 volume u_bounds sets weak total integral.
have q0 := lt_le_trans ltr01 q1.
have level0 n : 0 < level n by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
have mass0 i : 0 <= mass i.
  have h := @measure_nonnegative R X mu measure_mu (E i).
  by rewrite (sets i).2.1 lee_fin in h.
pose step (i : 'I_j) := total_scalar_cutoff (E i) (fun _ => p (level i.+2)).
pose term (i : 'I_j) := p (level i.+2)*mass i.
have cut_i i : Int (step i) (term i).
  have value := @measure_nonnegative_constant_subset_integral R X mu (E i) (p (level i.+2))%:E
    measure_mu (sets i).1 ltac:(by rewrite lee_fin; exact: real_power_nonnegative).
  rewrite (sets i).2.1 -EFinM in value.
  apply: (@real_subset_integral_total R X mu (E i) (fun _ => p (level i.+2)) (step i) (term i)%:E
    (@total_scalar_cutoff_on R X (E i) _) (@total_scalar_cutoff_off R X (E i) _)).1.
  apply: (measure_integral_graph_equivalent _ value)=> x z.
  case: (pselect (E i x))=> Ex.
  - by rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite !partial_function_zero_extension_off.
have I_sum : Int (fun x => \sum_i step i x) (\sum_i term i).
  exact: (@finite_signed_real_sum_integral R X 'I_j mu measure_mu (index_enum [the finType of 'I_j])
    step term (fun i _ => cut_i i)).
have base := @measure_nonnegative_constant_subset_integral R X mu setT (p (level 1%N))%:E
  measure_mu (measure_measurable_whole measure_mu) ltac:(by rewrite lee_fin; exact: real_power_nonnegative).
rewrite volume -EFinM in base.
have I_base : Int (fun _ => p (level 1%N)) (p (level 1%N)*area).
  by apply: (measure_integral_graph_equivalent _ base)=> x z;
    rewrite partial_function_zero_extension_on // real_total_integrand_graph.
have majorant := @real_total_integral_add R X mu measure_mu _ _ _ _ I_base I_sum.
have point x : p (u x) <= p (level 1%N)+(\sum_i step i x).
  have /andP[positive upper] := u_bounds x.
  have estimate := @menne_6_1_endpoint_dyadic_power R a q (u x) j q0 positive upper.
  apply: le_trans estimate _; rewrite lerD2l.
  apply: ler_sum=> i _; case: (boolP (level i.+1 < u x))=> above_threshold.
  - by rewrite /step total_scalar_cutoff_on.
  by rewrite /step total_scalar_cutoff_off //; move: above_threshold=> /negP.
have comparison : w <= p (level 1%N)*area+\sum_i term i.
  rewrite -lee_fin; apply: (@measure_integral_monotone R X mu measure_mu _ _ _ _ integral majorant).
  exact: (@real_total_pointwise_order_almost R X mu measure_mu _ _ point).
pose band (i : 'I_j) := level i.+2*real_power (mass i) q^-1.
have power_identity i : p (band i) = term i.
  rewrite /band /term (@real_power_product R (level i.+2) _ q (ltW (level0 _)) (real_power_nonnegative _ _)).
  by rewrite real_power_inverse_power.
have band0 i : 0 <= band i := mulr_ge0 (ltW (level0 _)) (real_power_nonnegative _ _).
have estimate i : band i <= (4*C)*cost i.
  have step_four : (2:R)^+i.+2 = 4*(2:R)^+i by rewrite !exprS; ring.
  have scaled := @ler_wpM2l R 4 (@ler0n R 4) _ _ (weak i).
  have regroup : a*(4*(2:R)^+i)*real_power (mass i) q^-1 = 4*(level i*real_power (mass i) q^-1) by ring.
  by rewrite /band step_four regroup -[(4*C)*cost i]mulrA.
have bound := @menne_6_1_endpoint_band_sum R 'I_j q (4*C) G band cost q1 (mulr_ge0 (@ler0n R 4) C0)
  G0 (fun i => conj (band0 i) (sets i).2.2) estimate total.
have sum_identity : \sum_i p (band i) = \sum_i term i.
  by apply: eq_bigr=> i _; exact: power_identity.
rewrite sum_identity in bound.
exact: (le_trans comparison (lerD (lexx _) bound)).
Qed.

End InterpolationEndpointIntegral.

Section InterpolationEndpointLowerLevel.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (u : X -> R).
Variables (q C G area w : R).
Local Notation level a n := (a*(2:R)^+n).
Local Notation E a i := [set x | level a i.+1 < u x].
Local Notation p x := (real_power x q).

Theorem menne_6_1_endpoint_remove_lower_level :
  is_measure mu -> 1 <= q -> 0 <= C -> 0 <= G -> mu setT = area%:E ->
  is_measure_integral mu (real_total_integrand (fun x => p (u x))) w%:E ->
  (forall a : R, 0 < a -> exists (j : nat) (mass cost : 'I_j -> R),
    (forall x, 0 <= u x <= level a j.+1) /\
    (forall i : 'I_j, measure_measurable mu (E a i) /\ mu (E a i) = (mass i)%:E /\ 0 <= cost i) /\
    (forall i : 'I_j, level a i*real_power (mass i) q^-1 <= C*cost i) /\ \sum_i cost i <= G) ->
  w <= p (4*C*G).
Proof.
move=> measure_mu q1 C0 G0 volume integral levels.
pose value := p (4*C*G).
have finite a : 0 < a -> w <= p (level a 1%N)*area+value.
  move=> a0; have [j [mass [cost [bounded [sets [weak total]]]]]] := levels a a0.
  exact: (@menne_6_1_endpoint_integral_bound R X mu u q a C G area j mass cost w
    measure_mu a0 q1 C0 G0 volume bounded sets weak total integral).
have area0 : 0 <= area.
  by have h := @measure_nonnegative R X mu measure_mu setT; rewrite volume lee_fin in h.
case: (ltP 0 area)=> [positive_area|area_le].
2: have zero : area = 0 by apply/eqP; rewrite eq_le area_le area0.
2: by have h := finite 1 ltr01; rewrite zero mulr0 add0r in h.
rewrite leNgt; apply/negP=> above.
have q0 := lt_le_trans ltr01 q1.
pose gap := (w-value)/(2*area).
have gap0 : 0 < gap by rewrite /gap divr_gt0 ?mulr_gt0 ?ltr0n // subr_gt0.
pose a := real_power gap q^-1/2.
have a0 : 0 < a := divr_gt0 (real_power_strictly_positive _ gap0) (@ltr0n R 2).
have h := finite a a0.
have scale : level a 1%N = real_power gap q^-1.
  by rewrite /a expr1 divfK ?pnatr_eq0.
rewrite scale (@real_power_inverse_power R gap q (ltW gap0) q0) in h.
have identity : gap*area = (w-value)/2.
  rewrite /gap; field; by rewrite gt_eqF ?pnatr_eq0.
rewrite identity -lerBlDr in h.
have half : (w-value)/2 < w-value.
  have d0 : 0 < w-value by rewrite subr_gt0.
  by rewrite ltr_pdivrMr ?ltr0n // -[ltLHS]mulr1 ltr_pM2l // ltr1n.
by have h' := le_lt_trans h half; rewrite ltxx in h'.
Qed.

End InterpolationEndpointLowerLevel.
