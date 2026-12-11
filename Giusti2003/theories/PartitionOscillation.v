(** Giusti (2003), Theorem 2.14, p. 67.
    Integrate the step function of cellwise mean oscillations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureRestriction
  MeasureVectorIntegralUP MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralComparison
  RestrictedIntegralIdentity RealSubsetIntegralGraph MeasureIntegralGraphEquivalence
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  TotalScalarCutoff FiniteMeasureBoundedNorm
  TotalFiniteNonnegativeIntegral RealTotalCharacteristicBounds RealPower.
From Giusti2003 Require Import PartitionOscillationPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PartitionOscillation.
Variables (R : realType) (X : choiceType) (I : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable Q : I -> set X.
Hypothesis hQ : forall i, measure_measurable mu (Q i).
Hypothesis hDisjoint : forall i j x, Q i x -> Q j x -> i=j.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation cell_integral i f a :=
  (is_measure_integral (measure_restrict mu (Q i)) (real_total_integrand f) a%:E).
Local Notation cut i f := (total_scalar_cutoff (Q i) f).

Definition giusti_partition_step (f : I -> X -> R) (x : X) :=
  \sum_i cut i (f i) x.

Lemma giusti_partition_step_on (f : I -> X -> R) i x :
  Q i x -> giusti_partition_step f x = f i x.
Proof.
move=> hx; rewrite /giusti_partition_step (bigD1 i) //= (total_scalar_cutoff_on _ hx).
rewrite big1 ?addr0 // => j hji.
apply: total_scalar_cutoff_off=> hJ.
by move: hji; rewrite (@hDisjoint j i x hJ hx) eqxx.
Qed.

Lemma giusti_partition_step_off (f : I -> X -> R) x :
  (forall i, ~ Q i x) -> giusti_partition_step f x = 0.
Proof.
move=> hx; apply: big1=> i _.
exact: total_scalar_cutoff_off (hx i).
Qed.

Lemma giusti_partition_step_integral (f : I -> X -> R) (d : I -> R) :
  (forall i x, 0 <= f i x) ->
  (forall i, cell_integral i (f i) (d i)) ->
  Int (giusti_partition_step f) (\sum_i d i).
Proof.
move=> hPos hd.
have hCut i : Int (cut i (f i)) (d i).
  have h := (@restricted_integral_zero_extension_iff R X mu hm (Q i) _ _ (hQ i)).1 (hd i).
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  exact: total_scalar_cutoff_integrand_graph.
have hCutPos i x : 0 <= cut i (f i) x.
  case: (pselect (Q i x))=> hx.
  - rewrite (total_scalar_cutoff_on _ hx); exact: hPos.
  by rewrite (total_scalar_cutoff_off _ hx).
have hCutE i : is_measure_integral mu (partial_function_total (fun x => (cut i (f i) x)%:E)) (d i)%:E.
  apply: (measure_integral_graph_equivalent _ (hCut i))=> x z.
  by rewrite real_total_integrand_graph.
have hPositive i x : (0 <= (cut i (f i) x)%:E)%E by rewrite lee_fin.
have h := @total_finite_nonnegative_integral R X I mu hm
  (fun i x => (cut i (f i) x)%:E) (fun i => (d i)%:E) hPositive hCutE.
have EFin_sum (v : I -> R) : ((\sum_i v i)%:E = \sum_i (v i)%:E)%E.
  exact: (big_morph _ EFinD erefl).
rewrite -EFin_sum in h.
apply: (measure_integral_graph_equivalent _ h)=> x z.
rewrite real_total_integrand_graph.
change ((\sum_i (cut i (f i) x)%:E)%E = z <-> (giusti_partition_step f x)%:E = z).
by rewrite /giusti_partition_step EFin_sum.
Qed.

Theorem giusti_2_14_partition_step_power (a m : I -> R) (p : R) :
  0 < p -> (forall i, mu (Q i) = (m i)%:E) ->
  Int (fun x => real_power (giusti_partition_step (fun i _ => a i) x) p)
    (\sum_i m i * real_power (a i) p).
Proof.
move=> hp hMass.
pose c i := real_power (a i) p.
have hCI i : cell_integral i (fun _ : X => c i) (m i * c i).
  have hmI := measure_restrict_is_measure hm (Q i).
  have hCell : measure_restrict mu (Q i) setT = (m i)%:E.
    by rewrite /measure_restrict setIT hMass.
  have h := @finite_measure_constant_integral R X (measure_restrict mu (Q i))
    hmI (m i) (c i) hCell.
  rewrite mulrC in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have hStep := giusti_partition_step_integral (fun i _ => real_power_nonnegative _ _) hCI.
apply: (measure_integral_graph_equivalent _ hStep)=> x z.
rewrite !real_total_integrand_graph.
case: (pselect (exists i, Q i x))=> [[i hx]|hx].
- by rewrite !(@giusti_partition_step_on _ i x) // /c.
have hOff i : ~Q i x by move=> hi; apply: hx; exists i.
by rewrite !giusti_partition_step_off // real_power_zero_base ?gt_eqF.
Qed.

Variables (V : lmodType R) (N : V -> R).
Hypothesis hN : is_real_norm N.
Local Notation TV := (real_norm_metric_space hN).

Theorem giusti_2_14_partition_oscillation_bound (u : X -> V)
    (m b l : I -> R) (y : I -> V) (p q L : R) :
  1 < p -> 1 < q -> p^-1+q^-1 = 1 ->
  (forall i, 0 < m i) -> (forall i, mu (Q i) = (m i)%:E) ->
  (forall i, 0 <= l i) ->
  (forall i, is_measure_vector_integral (measure_restrict mu (Q i))
    (partial_function_total (u : X -> TV)) (y i)) ->
  (forall i, cell_integral i (fun x => N (u x)) (b i)) ->
  (forall i, cell_integral i (fun x => real_power (N (u x)) p) (l i)) ->
  Int (fun x => real_power (N (u x)) p) L ->
  exists d : I -> R,
    (forall i, cell_integral i (fun x => N (u x-(m i)^-1 *: y i)) (d i)) /\
    let oscillation := giusti_partition_step (fun i _ => d i/m i) in
    Int (fun x => real_power (oscillation x) p)
      (\sum_i m i * real_power (d i/m i) p) /\
    \sum_i m i * real_power (d i/m i) p <= real_power 2 p * L.
Proof.
move=> hp hq hpq hM hMass hL0 hU hB hL hGlobal.
have hEach i : exists d : R, cell_integral i (fun x => N (u x-(m i)^-1 *: y i)) d /\
    m i * real_power (d/m i) p <= real_power 2 p * l i.
  have hmI := measure_restrict_is_measure hm (Q i).
  have hCell : measure_restrict mu (Q i) setT = (m i)%:E.
    by rewrite /measure_restrict setIT hMass.
  exact: (@giusti_2_14_cell_oscillation_power R X V N hN (measure_restrict mu (Q i)) hmI
    u (m i) p q (b i) (l i) (y i) (hM i) hCell hp hq hpq (hL0 i) (hU i) (hB i) (hL i)).
have [d hD] := choice hEach.
exists d; split; first by move=> i; exact: (hD i).1.
pose c i := real_power (d i/m i) p.
split.
- exact: (@giusti_2_14_partition_step_power (fun i => d i/m i) m p (lt_trans ltr01 hp) hMass).
have hStepL := giusti_partition_step_integral
  (fun i x => real_power_nonnegative (N (u x)) p) hL.
have hPoint x :
    giusti_partition_step (fun _ z => real_power (N (u z)) p) x <= real_power (N (u x)) p.
  case: (pselect (exists i, Q i x))=> [[i hx]|hx].
  - by rewrite (@giusti_partition_step_on _ i x).
  have hOff i : ~Q i x by move=> hi; apply: hx; exists i.
  by rewrite giusti_partition_step_off // real_power_nonnegative.
have hSum : \sum_i l i <= L.
  have h := @measure_integral_monotone R X mu hm _ _ _ _ hStepL hGlobal
    (@real_total_pointwise_order_almost R X mu hm _ _ hPoint).
  by move: h; rewrite lee_fin.
apply: le_trans (_ : (\sum_i m i * c i) <= (\sum_i real_power 2 p * l i)) _.
- by apply: ler_sum=> i _; exact: (hD i).2.
rewrite -big_distrr.
exact: (@ler_wpM2l R (real_power 2 p) (real_power_nonnegative _ _) _ _ hSum).
Qed.
End PartitionOscillation.
