(** MK2, Lemma 9.12. Combine the two comparison estimates of
    7.6, the gradient bound from 8.2 and the energy comparison
    with zero. This yields the derivative, slope and pinning
    bounds for the same comparison solution. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric EuclideanHomOperator
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential NormRegularity NormDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  RegularityStatement HoQualitative HoStatement EuclideanHomInnerCharts EuclideanLebesgueDimensions
  MeasureRestriction MeasureAlmostUP TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From MK2 Require Import VectorSobolevTrace EllipticOperators AreaSchauderFinalEstimate
  DecaySetupScalars DecaySolutionSlopes DecaySolutionPinningFromTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonSolutionEstimates.
Variables (R : realType) (k l : nat) (s : R).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X := (inner_metric_space (IP k)).
Local Notation H := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation onorm := (@euclidean_operator_norm R k l).
Local Notation OM := (real_norm_metric_space (@euclidean_operator_norm_is_norm R k l)).
Local Notation rho := (32*s).
Local Notation U := (@metric_open_ball R X (0:X) rho).
Local Notation B r := (@metric_closed_ball R X (0:X) r).
Local Notation mu := (measure_restrict (@euclidean_lebesgue_measure R k) U).
Local Notation norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation q := ((k%:R:R)/2).
Local Notation cp := (@mk2_9_2_pinning_constant R k).
Hypothesis hU : forall x, U x -> norm_domain_interior (N k) U x.
Variables (u g : E k -> E l) (Dg : E k -> H).
Local Notation Du := (@current_map_differential R k l U u).
Local Notation D2u := (@regularity_jet R k (E l) _ (IP l) U u 2%N).
Local Notation W := (@mk2_6_2_vector_w1p R k l U hU 2).
Local Notation Act := (@mk2_6_2_L_action R k l U hU U).
Local Notation energy := (norm (fun x => NH (Dg x))).

Theorem mk2_9_12_comparison_solution_estimates
    (Gamma0 Gamma2 Gamma8 tilt eps Lambda gamma cstar : R) (dG : H -> Hom H R^o) :
  (0 < k)%N -> 0 < s -> 0 <= Lambda -> cp <= cstar -> cstar*Lambda <= 1/16 ->
  0 <= Gamma0 -> 0 <= Gamma2 -> 0 <= Gamma8 ->
  norm_class_all_orders (hN k) (hN l) U u ->
  g 0 = 0 -> (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
  W g Dg -> W u Du ->
  @mk2_6_16_vector_w1p_zero_trace R k l U hU 2 (fun x => u x-g x) (fun x => Du x-Dg x) ->
  measure_almost_everywhere mu [set x : X | has_norm_differential (N k) (N l) setT g x (Dg x)] ->
  dG 0 = 0 ->
  (forall (w : E k -> E l) (Dw : E k -> H), W w Dw -> Act dG Dw 0 ->
    norm (fun x => NH (Du x-Dg x)) <= 3*norm (fun x => NH (Dg x-Dw x))) ->
  (@ho_scaled_norm R X OM onorm Du (B (rho/4)) rho (1/2) <= (Gamma0*real_power rho (-q)*energy)%:E)%E ->
  (@mk2_7_6_sixteenth_ball_sum R k l u (0%R:X) rho 2 <= (Gamma2*real_power rho (-q)*energy)%:E)%E ->
  energy <= Gamma8*real_power (256*s) q*tilt -> tilt <= eps ->
  let Delta1 := @mk2_9_2_comparison_derivative_constant R k Gamma0 Gamma2 Gamma8 in
  Delta1*eps <= Lambda -> Delta1*eps <= gamma/Num.sqrt (8*k%:R) ->
  [ /\ (forall x y, B (4*s) x -> B (2*s) y -> onorm (Du x)+rho*ZN 2%N (D2u y) <= Delta1*tilt),
    (forall x, B (4*s) x -> onorm (Du x) <= gamma/Num.sqrt (8*k%:R)) &
    forall x, B (4*s) x -> N l (u x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16 ].
Proof.
move=> k0 s0 Lambda0 cp_star small G00 G20 G80 smooth centred g_lip
  sobolev_g sobolev_u trace differential at_zero comparison low high gradient tilt_eps Delta1 small_Lambda slope_small.
have [derivative [slope lipschitz]] := @mk2_9_12_comparison_solution_slopes R k l u s Gamma0 Gamma2 Gamma8
  energy tilt eps Lambda (gamma/Num.sqrt (8*k%:R)) k0 s0 Lambda0 G00 G20 G80 smooth
  low high gradient tilt_eps small_Lambda slope_small.
have closed_ball t x : B t x <-> N k x <= t.
  change (is_true (mdist (0:X) x <= t) <-> is_true (N k x <= t)).
  by rewrite inner_metric_distanceE sub0r inner_normN.
have lip x y : N k x <= 4*s -> N k y <= 4*s -> N l (u x-u y) <= Lambda*N k (x-y).
  move=> Bx By; exact: lipschitz x y ((closed_ball _ _).2 Bx) ((closed_ball _ _).2 By).
have pinning := @mk2_9_12_comparison_pinning_from_energy_comparison R k l s Lambda cstar hU u g Du Dg dG
  k0 s0 Lambda0 cp_star small centred g_lip sobolev_g sobolev_u trace differential at_zero comparison lip.
split=> // x Bx; exact: pinning x ((closed_ball _ _).1 Bx).
Qed.

End DecayComparisonSolutionEstimates.
