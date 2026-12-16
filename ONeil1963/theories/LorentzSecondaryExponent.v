(** O'Neil (1963), Lemmas 2.4 and 2.5, p. 137.
    A decreasing profile first gives the weak bound by integration on
    (0,x]. The bound gives the power-integral estimate for a larger
    secondary exponent. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import RealPower RealPowerSuccessor RealPowerPositiveBaseIterate PowerCoverDensityScalars
  RealPowerRadialIntegral ExtendedRealOrderTopology MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  MeasureAbsoluteSummability MeasurableFunctionUP PartialExtendedOrderLoci PartialAbsolutePartsGraph
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff DisjointScalarCutoffSeries RealTotalCharacteristicBounds
  LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LorentzSecondaryExponent.
Variables (R : realType) (p q : R) (F : R -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation d := (q/p).
Local Notation power r t := (real_power t (r/p-1) * real_power (F t) r).
Local Notation cut r := (total_scalar_cutoff P (fun t => power r t)).

Theorem oneil_2_4_decreasing_profile_weak_bound (x A : R) :
  0 < p -> 0 < q -> 0 < x -> 0 <= A ->
  (forall t, 0 <= F t) -> (forall t u, 0 < t -> t <= u -> F u <= F t) ->
  is_measure_integral L (real_total_integrand (cut q)) A%:E ->
  real_power x p^-1 * F x <= real_power (d*A) q^-1.
Proof.
move=> p0 q0 x0 A0 F0 decreasing integral.
have d0 := divr_gt0 q0 p0.
have prefix := @positive_radius_power_integral R d x d0 x0.
have scaled := @real_total_integral_scale R R L LM _ _ (real_power (F x) q) prefix.
have order : measure_almost_everywhere L (partial_extended_le_locus
    (real_total_integrand (fun t => real_power (F x) q * positive_radius_power d x t)) (real_total_integrand (cut q))).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (real_power (F x) q * positive_radius_power d x t)%:E,(cut q t)%:E.
  rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
  rewrite /positive_radius_power; case: ifP=> [/andP[t0 tx]|outside].
  - have pos : P t := t0.
    rewrite (total_scalar_cutoff_on _ pos) [leLHS]mulrC.
    apply: (@ler_wpM2l R (real_power t (d-1)) (real_power_nonnegative _ _)).
    exact: real_power_monotone (F0 x) (decreasing t x t0 tx) q0.
  rewrite mulr0; case: (pselect (P t))=> at_t.
  - by rewrite (total_scalar_cutoff_on _ at_t); exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
  by rewrite (total_scalar_cutoff_off _ at_t).
have comparison := @measure_integral_monotone R R L LM _ _ _ _ scaled integral order.
rewrite lee_fin in comparison.
have scaled_comparison := @ler_wpM2r R d (ltW d0) _ _ comparison.
have same : real_power (F x) q * (d^-1*real_power x d) * d = real_power x d * real_power (F x) q.
  by field; rewrite ?(gt_eqF p0) ?(gt_eqF q0).
rewrite same in scaled_comparison.
have composition : real_power (real_power x p^-1 * F x) q = real_power x d * real_power (F x) q.
  rewrite real_power_product ?F0 ?real_power_nonnegative // real_power_positive_base_iterate //.
  by rewrite [p^-1 * q]mulrC.
have raised : real_power (real_power x p^-1 * F x) q <= d*A.
  by rewrite composition [d*A]mulrC; exact scaled_comparison.
have weighted0 := mulr_ge0 (real_power_nonnegative x p^-1) (F0 x).
by move: raised; rewrite (@real_power_le_root R _ _ _ weighted0 (mulr_ge0 (ltW d0) A0) q0).
Qed.

Theorem oneil_2_5_secondary_exponent_pointwise_bound (r K : R) :
  0 < p -> 0 < q -> q < r -> 0 <= K -> (forall t, 0 <= F t) ->
  (forall t, 0 < t -> real_power t p^-1 * F t <= K) ->
  forall t, cut r t <= real_power K (r-q) * cut q t.
Proof.
move=> p0 q0 qr K0 F0 weak t.
case: (pselect (P t))=> t0; last by rewrite !(total_scalar_cutoff_off _ t0) mulr0.
rewrite !(total_scalar_cutoff_on _ t0).
have rq0 : 0 < r-q by rewrite subr_gt0.
have weighted0 := mulr_ge0 (real_power_nonnegative t p^-1) (F0 t).
have bound := @real_power_monotone R _ _ _ weighted0 (weak t t0) rq0.
have factors : power r t = real_power (real_power t p^-1 * F t) (r-q) * power q t.
  rewrite real_power_product ?F0 ?real_power_nonnegative // real_power_positive_base_iterate //.
  have arrange :
    real_power t (p^-1*(r-q))*real_power (F t) (r-q)*
      (real_power t (q/p-1)*real_power (F t) q) =
    (real_power t (p^-1*(r-q))*real_power t (q/p-1))*
      (real_power (F t) (r-q)*real_power (F t) q) by ring.
  rewrite arrange -real_power_add_exponents_positive // -real_power_nonnegative_exponents_add ?F0 ?ltW //.
  have exponents : p^-1*(r-q)+(q/p-1) = r/p-1 by ring.
  by rewrite exponents subrK.
rewrite factors.
exact (@ler_wpM2r R _ (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _)) _ _ bound).
Qed.

Theorem oneil_2_5_secondary_exponent_integral (r A : R) :
  0 < p -> 0 < q -> q < r -> 0 <= A ->
  (forall t, 0 <= F t) -> (forall t u, 0 < t -> t <= u -> F u <= F t) ->
  is_measure_integral L (real_total_integrand (cut q)) A%:E ->
  is_measure_measurable_function L (real_total_integrand (cut r)) ->
  exists v : R, is_measure_integral L (real_total_integrand (cut r)) v%:E /\
    0 <= v /\ v <= real_power (real_power (d*A) q^-1) (r-q)*A.
Proof.
move=> p0 q0 qr A0 F0 decreasing integral measured.
pose K := real_power (d*A) q^-1.
pose majorant t := real_power K (r-q)*cut q t.
have K0 : 0 <= K := real_power_nonnegative _ _.
have weak t (t0 : 0 < t) := @oneil_2_4_decreasing_profile_weak_bound t A p0 q0 t0 A0 F0 decreasing integral.
have point_bound := @oneil_2_5_secondary_exponent_pointwise_bound r K p0 q0 qr K0 F0 weak.
have output0 t : 0 <= cut r t :=
  nonnegative_scalar_cutoff P (fun u => mulr_ge0 (real_power_nonnegative u (r/p-1)) (real_power_nonnegative (F u) r)) t.
have int_majorant := @real_total_integral_scale R R L LM _ _ (real_power K (r-q)) integral.
have dominates : measure_almost_everywhere L (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (cut r))) (real_total_integrand majorant)).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (`|cut r t|)%:E,(majorant t)%:E; split.
  - exists (cut r t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin (ger0_norm (output0 t)); exact: point_bound.
have sum_majorant : is_measure_summable L (real_total_integrand majorant).
  by exists (real_power K (r-q)*A).
have [v int_v] := (@measure_dominated_summable R R L LM _ _ measured sum_majorant dominates).1.
exists v; split=> //.
split.
- have hlo := @measure_lower_integral_nonnegative R R L LM _
    (@real_total_nonnegative_almost R R L LM _ output0).
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) int_v.2.2) lee_fin in hlo.
rewrite -lee_fin; apply: (@measure_integral_monotone R R L LM _ _ _ _ int_v int_majorant).
apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
exists (cut r t)%:E,(majorant t)%:E; by rewrite !real_total_integrand_graph lee_fin; split=> //; split.
Qed.

End LorentzSecondaryExponent.
