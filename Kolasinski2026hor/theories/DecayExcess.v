(** Kolasiński, Definition 9.8. The closed cylinders and base
    and nearest-point domains give the four normalised excesses.
    Integrals are written using the upper integral on the indicated
    subset. For the measurable finite integrands in the estimates
    this is the value of the ordinary integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm
  EuclideanHomOperator MetricSubsetBackground MeasureUP MeasureBasic MeasureSubsetIntegral MeasureIntegralBounds MeasureAlmostUP MeasureAlmostBasic
  MeasureUpperIntegralMonotone MeasureUpperIntegralNonnegative PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci ExtendedPositivePower RealPower RealPowerNaturalHausdorff
  RealPowerHalfNatural SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From MK2 Require Import HeightCylinderGeometry Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayExcess.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation onorm := (@euclidean_operator_norm R n n).
Variables (U : set (X n)) (T : GA) (a : X n) (s : R).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation cyl := (mk2_closed_cylinder T a s s).

Definition mk2_9_8_graph_cylinder (p : Hom (E n) (E k)) (A : set (X k)) : set (X n) :=
  U `&` cyl `&` ((fun z : X n => (p z : X k)) @^-1` A).

Definition mk2_9_8_nearest_cylinder (M : set (X n)) : set (X n) :=
  U `&` cyl `&` federer1959_unp M.

Definition mk2_9_8_normalised_excess (exponent : nat) (integral : \bar R) : \bar R :=
  extended_positive_power ((s^-exponent)%:E * integral)%E (1/2).

Lemma mk2_9_8_normalised_excess_square (exponent : nat) (integral : \bar R) :
  0 < s -> (0 <= integral < +oo)%E ->
  let e := fine (mk2_9_8_normalised_excess exponent integral) in
  0 <= e /\ mk2_9_8_normalised_excess exponent integral = e%:E /\
  integral = ((real_power s (exponent%:R/2)*e)^+2)%:E.
Proof.
move=> s0 /andP[nonnegative finite_I] e.
have fin : integral \is a fin_num by rewrite (ge0_fin_numE nonnegative).
pose mass := fine integral.
have mass0 : 0 <= mass := fine_ge0 nonnegative.
have scale0 : 0 < s^+exponent := exprn_gt0 exponent s0.
have x0 : 0 <= s^-exponent*mass.
  apply: mulr_ge0 _ mass0.
  by rewrite invr_ge0; exact: ltW scale0.
have power_root (x : R) : 0 <= x -> real_power x (1/2) = Num.sqrt x.
  move=> x0'; case: (eqVneq x 0)=> [-> | different].
  - by rewrite real_power_zero_base ?sqrtr0 // divf_neq0 ?oner_eq0 ?pnatr_eq0.
  have positive : 0 < x by rewrite lt_def different x0'.
  exact: (real_power_positive_square_root positive).
have eE : mk2_9_8_normalised_excess exponent integral = (Num.sqrt (s^-exponent*mass))%:E.
  by rewrite /mk2_9_8_normalised_excess -(fineK fin) -EFinM /extended_positive_power -/mass power_root.
have eR : e = Num.sqrt (s^-exponent*mass) by rewrite /e eE.
rewrite eR eE; split; first exact: sqrtr_ge0.
split; first reflexivity.
have power_square : (real_power s (exponent%:R/2))^+2 = s^+exponent.
  by rewrite (@real_power_half_natural R s exponent s0) -exprM [(exponent*2)%N]mulnC exprM sqr_sqrtr ?ltW.
rewrite exprMn power_square (sqr_sqrtr x0) mulrA mulfV ?gt_eqF // mul1r.
exact: esym (fineK fin).
Qed.

Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (A : set (X k)) (v : X k -> X l).

Definition mk2_9_8_phi : \bar R :=
  mk2_9_8_normalised_excess k.+2
    (measure_subset_upper_integral mu (mk2_9_8_graph_cylinder p A)
      (real_total_integrand (fun z => (N l (q z-v (p z)))^+2))).

Definition mk2_9_8_psi (graph_tangent : X k -> GA) : \bar R :=
  mk2_9_8_normalised_excess k
    (measure_subset_upper_integral ambient (pi @^-1` (mk2_9_8_graph_cylinder p A))
      (real_total_integrand (fun z : GB =>
        (onorm ((set_val (graph_tangent (p z.1)) : Hom (E n) (E n))-set_val z.2))^+2))).

Definition mk2_9_8_tau : \bar R :=
  mk2_9_8_normalised_excess k (mk2_squared_tilt T ambient (U `&` cyl)).

Definition mk2_9_8_beta (M : set (X n)) : \bar R :=
  mk2_9_8_normalised_excess k.+2
    (measure_subset_upper_integral mu (mk2_9_8_nearest_cylinder M)
      (partial_function_total (fun z => extended_positive_power (federer1959_distance M z) 2))).

Theorem mk2_9_14_beta_le_phi (M : set (X n)) :
  is_measure mu -> 0 < s ->
  mk2_9_8_nearest_cylinder M `<=` mk2_9_8_graph_cylinder p A ->
  (forall z, mk2_9_8_nearest_cylinder M z ->
    (federer1959_distance M z <= (N l (q z-v (p z)))%:E)%E) ->
  (mk2_9_8_beta M <= mk2_9_8_phi)%E.
Proof.
move=> measure_mu s0 included dist_le.
pose F := partial_function_zero_extension 0%E (mk2_9_8_nearest_cylinder M)
  (partial_function_total (fun z => extended_positive_power (federer1959_distance M z) 2)).
pose G := partial_function_zero_extension 0%E (mk2_9_8_graph_cylinder p A)
  (real_total_integrand (fun z => (N l (q z-v (p z)))^+2)).
have compare : measure_almost_everywhere mu (partial_extended_le_locus F G).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu)).
  move=> z _.
  case: (pselect (mk2_9_8_nearest_cylinder M z))=> on_D.
  - have on_C := included z on_D.
    exists (extended_positive_power (federer1959_distance M z) 2), ((N l (q z-v (p z)))^+2)%:E.
    split; first by apply/partial_function_zero_extension_graph; left; split.
    split; first by apply/partial_function_zero_extension_graph; left; split=> //; exact/real_total_integrand_graph.
    have nonnegative : (0 <= federer1959_distance M z)%E.
      apply: le_ereal_inf_tmp=> b [w _ <-]; by rewrite lee_fin inner_norm_nonnegative.
    have bound := @extended_positive_power_monotone R _ _ 2 nonnegative (dist_le z on_D) (ltr0n R 2).
    have square : extended_positive_power (N l (q z-v (p z)))%:E 2 =
        ((N l (q z-v (p z)))^+2)%:E.
      by rewrite /extended_positive_power (@real_power_natural_exponent R _ 2 (inner_norm_nonnegative (IP l) _)).
    by rewrite square in bound.
  case: (pselect (mk2_9_8_graph_cylinder p A z))=> on_C.
  - exists 0%E, ((N l (q z-v (p z)))^+2)%:E.
    split; first by apply/partial_function_zero_extension_graph; right; split.
    split; first by apply/partial_function_zero_extension_graph; left; split=> //; exact/real_total_integrand_graph.
    by rewrite lee_fin sqr_ge0.
  exists 0%E, 0%E; split; first by apply/partial_function_zero_extension_graph; right; split.
  split; first by apply/partial_function_zero_extension_graph; right; split.
  exact: lexx.
have mass_compare : (measure_upper_integral mu F <= measure_upper_integral mu G)%E :=
  @measure_upper_integral_monotone R (X n) mu measure_mu F G compare.
have nonnegative_mass : (0 <= measure_upper_integral mu F)%E.
  apply: (@measure_upper_integral_nonnegative R (X n) mu measure_mu F).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu)).
  move=> z _; case: (pselect (mk2_9_8_nearest_cylinder M z))=> on_D.
  - exists (extended_positive_power (federer1959_distance M z) 2); split; last exact: extended_positive_power_nonnegative.
    by apply/partial_function_zero_extension_graph; left; split.
  exists 0%E; split; last exact: lexx.
  by apply/partial_function_zero_extension_graph; right; split.
have factor0 : (0 <= (s^-k.+2)%:E)%E by rewrite lee_fin invr_ge0 exprn_ge0 ?ltW.
apply: (@extended_positive_power_monotone R _ _ (1/2)).
- exact: mule_ge0 factor0 nonnegative_mass.
- change (((s^-k.+2)%:E*measure_upper_integral mu F <=
             (s^-k.+2)%:E*measure_upper_integral mu G))%E.
  exact (lee_wpmul2l factor0 mass_compare).
by rewrite divr_gt0 ?ltr0n.
Qed.

End DecayExcess.
