(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    Multiply the weak endpoint bounds by the distribution weight and
    integrate the resulting finite majorant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureDensityNullSets MeasureIntegralScaleLaw MeasureUpperIntegralScale
  MeasureIntegralAddition PartialExtendedArithmetic ExtendedRealPartial
  PartialFunctionUP PartialFunctionBasic
  LebesgueScalarMeasure RealPower RealPowerSuccessor ExtendedRealOrderTopology.
From Giusti2003 Require Import MarcinkiewiczDistributionIntegral MarcinkiewiczPieceFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedLevel.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation Int f a := (is_measure_integral Leb (partial_function_total f) a%:E).

Lemma giusti_marcinkiewicz_integral_level_scale (f : R -> extended_real_line R) (c a : R) :
  Int f a -> Int (fun t => (c%:E * f t)%E) (c*a).
Proof.
move=> hF.
case: (eqVneq c 0)=> [->|hc].
- rewrite mul0r.
  apply: (measure_integral_graph_equivalent _ (measure_extended_zero_integral hLeb))=> t z.
  change (0%E = z <-> (0%E * f t)%E = z).
  by rewrite mul0e.
have h := @measure_integral_nonzero_scale R R Leb hLeb c _ _ hc hF.
rewrite -EFinM in h.
apply: (measure_integral_graph_equivalent _ h)=> t z.
change ((exists w : extended_real_line R, f t = w /\ (c%:E*w)%E = z) <->
  (c%:E*f t)%E = z).
split; first by move=> [w [<- hw]].
by move=> hz; exists (f t).
Qed.

Lemma giusti_marcinkiewicz_integral_level_add
    (f g : R -> extended_real_line R) (a b : R) :
  (forall t, (0 <= f t)%E) -> (forall t, (0 <= g t)%E) ->
  Int f a -> Int g b -> Int (fun t => (f t+g t)%E) (a+b).
Proof.
move=> hf hg hF hG.
have hSum := @measure_integral_add R R Leb hLeb _ _ _ _ (a+b)%:E hF hG erefl.
apply: (measure_integral_graph_equivalent _ hSum)=> t z.
rewrite partial_extended_function_add_graph.
change ((exists u v : extended_real_line R, f t = u /\ g t = v /\
  extended_add u v = Some z) <-> (f t+g t)%E = z).
have hAdd : adde_def (f t) (g t).
  move: (hf t) (hg t); by case: (f t); case: (g t).
split.
- move=> [u [v [<- [<- hz]]]].
  by move: hz; rewrite /extended_add hAdd=> [[<-]].
move=> hz; exists (f t), (g t); split=> //; split=> //.
by rewrite /extended_add hAdd hz.
Qed.

Lemma giusti_marcinkiewicz_weight_product (p q K t : R) (m : \bar R) :
  0 < t ->
  ((giusti_distribution_weight p t)%:E * ((K*real_power t (-q))%:E * m))%E =
  ((p*K)%:E * ((giusti_marcinkiewicz_positive_level_power (p-q-1) t)%:E * m))%E.
Proof.
move=> ht; rewrite /giusti_distribution_weight /giusti_marcinkiewicz_positive_level_power ht.
rewrite !muleA -!EFinM.
have -> : p * real_power t (p-1) * (K * real_power t (-q)) =
    p*K * (real_power t (p-1) * real_power t (-q)) by ring.
rewrite -real_power_add_exponents_positive //.
by rewrite (_ : p-1 + -q = p-q-1) //; ring.
Qed.
End WeightedLevel.
