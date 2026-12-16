(** MK2, proof of Lemma 9.12. Apply Gilbarg and Trudinger
    (7.44) to the scalar trace components and sum their
    squared estimates with the Hilbert norm of the gradient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal normedtype lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanHomInnerCharts CoveringFamilyUP MetricClosedBalls
  InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters FiniteCoordinates NormDifferentialUP
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  TopologicalBorel BorelRegularMeasureUP TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  LinfinitySequenceEnvelope FiniteLpLowerLimitFiniteness MeasureFiniteRealSumIntegral
  SummableRealFunctionUP RealPower RealPowerNaturalHausdorff ExtendedPositivePower.
From GT2001 Require Import SobolevGradientLength.
From MK2 Require Import VectorSobolevTrace DirichletCoordinatePoincare
  DecaySolutionTraceCoordinates DecaySolutionVectorEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionPoincare.
Variables (R : realType) (k l : nat) (r : R).
Local Notation E n := (R_n R n).
Local Notation IP n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (IP k)).
Local Notation N n := (inner_norm (IP n)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation H := (Hom (E k) (E l)).
Local Notation U := (@metric_open_ball R X (0:X) r).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation mu := (measure_restrict Leb U).
Local Notation is_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R k) U).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (@coordinate_basis R k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Hypothesis hU : forall x, U x -> norm_domain_interior (N k) U x.

Lemma mk2_9_12_lp_squared_integral (f : X -> R) :
  L f -> Int (fun x => (f x)^+2) ((norm f)^+2).
Proof.
move=> lp_f.
have lp_abs := @total_scalar_lp_absolute R X mu is_mu (2:R)%:E f lp_f.
have norm_abs : norm (fun x => `|f x|) = norm f.
  apply/le_anti/andP; split.
  - by apply: (@finite_total_scalar_lp_norm_order R X mu is_mu (2:R)%:E _ _ lp_abs lp_f);
       move=> x; rewrite normr_id.
  - by apply: (@finite_total_scalar_lp_norm_order R X mu is_mu (2:R)%:E _ _ lp_f lp_abs);
       move=> x; rewrite normr_id.
have norm0 : 0 <= norm f := function_seminorm_nonnegative
  (@finite_total_scalar_lp_norm_laws R X mu is_mu (2:R)%:E) lp_f.
have h := @nonnegative_total_lp_power_integral R X mu is_mu 2 (fun x => `|f x|) lp_abs
  (fun x => normr_ge0 (f x)).
rewrite norm_abs (@real_power_natural_exponent R (norm f) 2 norm0) in h.
have real_integral : Int (fun x => real_power `|f x| 2) ((norm f)^+2).
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ h)=> x z.
  by rewrite real_total_integrand_graph /extended_positive_power.
have squares : (fun x : X => real_power `|f x| 2) = (fun x => (f x)^+2).
  apply: funext=> x.
  by rewrite (@real_power_natural_exponent R _ 2 (normr_ge0 (f x))) -normrX ger0_norm ?sqr_ge0.
by rewrite squares in real_integral.
Qed.

Theorem mk2_9_12_comparison_vector_poincare (u : E k -> E l) (Du : E k -> H) :
  (0 < k)%N -> 0 < r ->
  @mk2_6_16_vector_w1p_zero_trace R k l U hU 2 u Du ->
  norm (fun x => N l (u x)) <= (2*r)*norm (fun x => NH (Du x)).
Proof.
move=> k0 r0 trace.
pose mass := omega*r^+k.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R k).2.
have mass0 : 0 < mass := mulr_gt0 omega0 (exprn_gt0 k r0).
have open_U : open U := @metric_open_ball_open R X (0:X) r.
have borel_U : borel_set U := @open_borel_set X U open_U.
have measurable_U : measure_measurable Leb U.
  exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R k) open_U).
have volume : Leb U = mass%:E.
  have ball : U = [set z : X | `|z-(0:X)| < r].
    by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym
      inner_metric_distanceE inner_norm_topologyE.
  by rewrite ball (@euclidean_ball_measure R k (0:X) r r0).
have restricted_volume : mu setT=mass%:E by rewrite /measure_restrict setIT.
have [scalar_trace [lp_u lp_Du]] := @mk2_9_12_comparison_scalar_zero_trace R k l U hU measurable_U
  mass u Du (ltW mass0) restricted_volume trace.
have radius : real_power (mass/omega) (k%:R)^-1 = r.
  rewrite /mass [omega * _]mulrC mulfK ?gt_eqF // -(@real_power_natural_exponent R r k (ltW r0)).
  by rewrite real_power_root_cancel ?ltW ?ltr0n.
pose a j := (norm (fun x => u x j))^+2.
pose b j i := (norm (fun x => Du x (e i) j))^+2.
have compare j : a j <= (2*r)^+2 * \sum_i b j i.
  pose grad x := [ffun i => Du x (e i) j].
  have lp_grad : L (fun x => N k (grad x)).
    apply: (@gt_sobolev_gradient_length_lp R X k mu is_mu 2 (ler1n R 2)).
    move=> i; have value : (fun x : X => grad x i) = (fun x => Du x (e i) j).
      by apply: funext=> x; rewrite /grad ffunE.
    by rewrite value; exact: (lp_Du i j).1.
  have bound := @mk2_6_11_coordinate_poincare R k U hU borel_U 2 mass k0 (ltr1n R 2)
    mass0 volume (fun x => u x j) (fun i x => Du x (e i) j) (scalar_trace j) (fun i => lp_Du i j).
  rewrite radius in bound.
  have pos f : L f -> 0 <= norm f.
    exact: (function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R X mu is_mu (2:R)%:E)).
  have grad_norm_squared : (norm (fun x => N k (grad x)))^+2 = \sum_i b j i.
    have integral := mk2_9_12_lp_squared_integral lp_grad.
    have term i : Int (fun x => (grad x i)^+2) (b j i).
      have values : (fun x : X => (grad x i)^+2) = (fun x => (Du x (e i) j)^+2).
        by apply: funext=> x; rewrite /grad ffunE.
      by rewrite values; exact: mk2_9_12_lp_squared_integral (lp_Du i j).1.
    have parts := @mk2_9_12_vector_energy_coordinates R X k mu grad (fun i => b j i)
      is_mu (fun i => sqr_ge0 _) term.
    exact: EFin_inj (measure_integral_unique integral parts).
  rewrite -{1}(grad_norm_squared) /a -exprMn.
  have radius0 : 0 <= 2*r by rewrite mulr_ge0 ?ler0n ?ltW.
  rewrite (ler_sqr (pos _ (lp_u j)) (mulr_ge0 radius0 (pos _ lp_grad))).
  apply: le_trans bound _.
  have radius_le : r <= 2*r by lra.
  exact (@ler_wpM2r R _ (pos _ lp_grad) r (2*r) radius_le).
have [v [w [int_v int_w estimate]]] := @mk2_9_12_vector_poincare_from_coordinates R X k l
  mu u Du a b r is_mu (fun j => sqr_ge0 _) (fun j i => sqr_ge0 _)
  (fun j => mk2_9_12_lp_squared_integral (lp_u j)) (fun j i => mk2_9_12_lp_squared_integral (lp_Du i j).1) compare.
have [_ [_ [lp_value [lp_gradient _]]]] := trace.1.
have eq_v := EFin_inj (measure_integral_unique int_v (mk2_9_12_lp_squared_integral lp_value)).
have eq_w := EFin_inj (measure_integral_unique int_w (mk2_9_12_lp_squared_integral lp_gradient)).
have pos f : L f -> 0 <= norm f.
  exact: (function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R X mu is_mu (2:R)%:E)).
have right0 : 0 <= (2*r)*norm (fun x => NH (Du x)).
  exact: mulr_ge0 (mulr_ge0 (ler0n R 2) (ltW r0)) (pos _ lp_gradient).
rewrite -(ler_sqr (pos _ lp_value) right0) exprMn -eq_v -eq_w.
exact: estimate.
Qed.

End DecaySolutionPoincare.
