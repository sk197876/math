(** MK2, 9.11–9.12. Choose the comparison solution by 7.6 at
    radius 32s. Its Dirichlet comparison, original equation,
    and estimates all refer to this same solution. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  EuclideanHomOperator MetricClosedBalls CoveringFamilyUP CurrentMapDifferential
  NormRegularity NormDifferentialUP NormDifferentialDirectional NormHigherDifferentialUP NormHigherDifferentialFirst
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne ContinuousMultilinearNorm
  RegularityStatement HoQualitative EllipticSystemForms EuclideanLebesgueDimensions MeasureRestriction
  MeasureAlmostUP MeasureIntegralUP SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From MK2 Require Import AreaIntegrand AreaIntegrandOrigin AreaApproximation EllipticOperators
  VectorSobolevTrace DecaySetupScalars DecaySolutionTiltScaling DecayComparisonSolutionEstimates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonSolution.
Variables (R : realType) (m l : nat).
Local Notation k := m.+1.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X := (inner_metric_space (IP k)).
Local Notation H := (Hom (E k) (E l)).
Local Notation onorm := (@euclidean_operator_norm R k l).
Local Notation Hform := (@euclidean_hom_inner_productP R k l).
Local Notation NH := (inner_norm Hform).
Local Notation hH := (inner_norm_real_norm Hform).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation Z j := (@ContinuousMultilinear.space R j H R^o NH NS hH hS).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j H R^o NH NS hH hS).
Local Notation ZN j := (@ContinuousMultilinear.norm R j H R^o NH NS hH hS).
Local Notation hZ j := (@ContinuousMultilinear.laws R j H R^o NH NS hH hS).
Local Notation U r := (@metric_open_ball R X (0:X) r).
Local Notation B r := (@metric_closed_ball R X (0:X) r).
Local Notation hU r := (@ho_open_ball_interior R k (0:X) r).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation mu r := (measure_restrict L (U r)).
Local Notation energy r Dg := (finite_total_scalar_lp_norm (mu r) (2:R)%:E (fun x => NH (Dg x))).
Local Notation UZN j := (@ContinuousMultilinear.norm R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation D r u := (@current_map_differential R k l (U r) u).
Local Notation D2 r u := (@regularity_jet R k (E l) _ (IP l) (U r) u 2%N).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation cp := (@mk2_9_2_pinning_constant R k).
Local Notation Delta Gamma0 Gamma2 Gamma8 := (@mk2_9_2_comparison_derivative_constant R k Gamma0 Gamma2 Gamma8).
Local Notation first F x := (continuous_multilinear_one_operator (hZ 1%N) (F 1%N x)).

Theorem mk2_9_12_comparison_solution_dirichlet_data :
  exists (kappa Gamma0 Gamma2 : R) (Dphi dG : H -> Hom H R^o),
    0 < kappa <= 1 /\ 0 < Gamma0 /\ 0 < Gamma2 /\
    (forall z, has_norm_differential NH NS setT Phi z (Dphi z)) /\
    forall s (g : E k -> E l) Lambda Gamma8 tilt eps gamma cstar,
      0 < s -> 0 <= Lambda -> Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 ->
      g 0 = 0 -> (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
      0 <= Gamma8 -> tilt <= eps ->
      (forall Fg, measure_almost_everywhere (mu (32*s))
        [set x : X | has_norm_differential (N k) (N l) setT g x (Fg x)] ->
        total_scalar_lp (mu (32*s)) (2:R)%:E (fun x => NH (Fg x)) ->
        energy (32*s) Fg <= Gamma8*real_power (256*s) (k%:R/2)*tilt) ->
      Delta Gamma0 Gamma2 Gamma8*eps <= Lambda ->
      Delta Gamma0 Gamma2 Gamma8*eps <= gamma/Num.sqrt (8*k%:R) ->
      exists (u : E k -> E l) (Fg : X -> H),
        norm_class_all_orders (hN k) (hN l) (U (32*s)) u /\
        @mk2_6_16_vector_w1p_zero_trace R k l (U (32*s)) (hU (32*s)) 2
          (fun x => u x-g x) (fun x => D (32*s) u x-Fg x) /\
        @mk2_6_2_L_action R k l (U (32*s)) (hU (32*s)) (U (32*s)) dG (D (32*s) u) 0 /\
        (forall theta, is_elliptic_system_test (U ((32*s)/4)) theta ->
          is_measure_integral L (real_total_integrand
            (fun x => Dphi (D (32*s) u x) (@current_map_differential R k l setT theta x))) 0%E) /\
        (forall x y, B (4*s) x -> B (2*s) y ->
          onorm (D (32*s) u x)+(32*s)*UZN 2%N (D2 (32*s) u y) <= Delta Gamma0 Gamma2 Gamma8*tilt) /\
        (Delta Gamma0 Gamma2 Gamma8*tilt <= Delta Gamma0 Gamma2 Gamma8*eps <= Lambda) /\
        (forall x, B (4*s) x -> onorm (D (32*s) u x) <= gamma/Num.sqrt (8*k%:R)) /\
        (forall x, B (4*s) x -> N l (u x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16) /\
        @mk2_6_2_vector_w1p R k l (U (32*s)) (hU (32*s)) 2 g Fg /\
        @mk2_6_2_vector_w1p R k l (U (32*s)) (hU (32*s)) 2 u (D (32*s) u) /\
        measure_almost_everywhere (mu (32*s))
          [set x : X | has_norm_differential (N k) (N l) setT g x (Fg x)] /\
        forall w Fw,
          @mk2_6_2_vector_w1p R k l (U (32*s)) (hU (32*s)) 2 w Fw ->
          @mk2_6_2_L_action R k l (U (32*s)) (hU (32*s)) (U (32*s)) dG Fw 0 ->
          energy (32*s) (fun x => D (32*s) u x-Fg x) <= 3*energy (32*s) (fun x => Fg x-Fw x).
Proof.
have [kappa [epsilon [Gamma0 [G [F [FG [Gamma data]]]]]]] := @mk2_7_6_smooth_area_approximation R m l.
move: data=> [kappa_range [_ [Gamma00 [Gamma0s [_ [differentials [agreement [_ [_ solutions]]]]]]]]].
have actual z : has_norm_differential NH NS setT Phi z (first F z).
  exact: ((@norm_higher_differential_first R H R^o NH NS hH hS
    (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) setT Phi z (F 1%N z)).1
    (differentials 1%N z).1).
have at_zero : first FG 0 = 0.
  have [_ [origin _]] := @mk2_7_3_area_origin_differentials R m l.
  have inside : NH 0 <= kappa by rewrite inner_norm0; exact: ltW (andP kappa_range).1.
  rewrite -(agreement 1%N 0 inside).
  exact (@norm_differential_unique R H R^o NH NS hH hS setT Phi 0 (first F 0) 0 (actual 0) origin).
exists kappa, Gamma0, (Gamma 2%N), (fun z => first F z), (fun z => first FG z).
split=> //; split=> //; split; first exact: Gamma0s.
split=> // s g Lambda Gamma8 tilt eps gamma cstar s0 Lambda0 small_kappa cp_star small centred lip
  Gamma80 tilt_eps gradient eps_Lambda eps_slope.
have rho0 : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
have L_range : 0 <= Lambda <= kappa by rewrite Lambda0 small_kappa.
have [u [Fg [data [differential [_ [original [_ [low high]]]]]]]] := solutions (32*s) g Lambda rho0 L_range lip.
have [smooth [sobolev_g [sobolev_u [trace [stationary compare]]]]] := data.
have energy_tilt := gradient Fg differential sobolev_g.2.2.2.1.
have [derivative slope height] := @mk2_9_12_comparison_solution_estimates R k l s (hU (32*s)) u g Fg
  Gamma0 (Gamma 2%N) Gamma8 tilt eps Lambda gamma cstar (fun x => first FG x)
  (ltn0Sn m) s0 Lambda0 cp_star small (ltW Gamma00) (ltW (Gamma0s 2%N)) Gamma80
  smooth centred lip sobolev_g sobolev_u trace differential at_zero compare low (high 2%N)
  energy_tilt tilt_eps eps_Lambda eps_slope.
have [_ small_tilt] := @mk2_9_12_comparison_derivative_tilt_bound R k s Gamma0 (Gamma 2%N) Gamma8
  (energy (32*s) Fg) tilt eps (ltn0Sn m) s0 (ltW Gamma00) (ltW (Gamma0s 2%N)) Gamma80 energy_tilt tilt_eps.
have small_bound : Delta Gamma0 (Gamma 2%N) Gamma8*tilt <= Delta Gamma0 (Gamma 2%N) Gamma8*eps <= Lambda.
  by rewrite small_tilt eps_Lambda.
by exists u, Fg; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
Qed.

Theorem mk2_9_12_comparison_solution_with_trace :
  exists (kappa Gamma0 Gamma2 : R) (Dphi dG : H -> Hom H R^o),
    0 < kappa <= 1 /\ 0 < Gamma0 /\ 0 < Gamma2 /\
    (forall z, has_norm_differential NH NS setT Phi z (Dphi z)) /\
    forall s (g : E k -> E l) Lambda Gamma8 tilt eps gamma cstar,
      0 < s -> 0 <= Lambda -> Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 ->
      g 0 = 0 -> (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
      0 <= Gamma8 -> tilt <= eps ->
      (forall Fg, measure_almost_everywhere (mu (32*s))
        [set x : X | has_norm_differential (N k) (N l) setT g x (Fg x)] ->
        total_scalar_lp (mu (32*s)) (2:R)%:E (fun x => NH (Fg x)) ->
        energy (32*s) Fg <= Gamma8*real_power (256*s) (k%:R/2)*tilt) ->
      Delta Gamma0 Gamma2 Gamma8*eps <= Lambda ->
      Delta Gamma0 Gamma2 Gamma8*eps <= gamma/Num.sqrt (8*k%:R) ->
      exists (u : E k -> E l) (Fg : X -> H),
        norm_class_all_orders (hN k) (hN l) (U (32*s)) u /\
        @mk2_6_16_vector_w1p_zero_trace R k l (U (32*s)) (hU (32*s)) 2
          (fun x => u x-g x) (fun x => D (32*s) u x-Fg x) /\
        @mk2_6_2_L_action R k l (U (32*s)) (hU (32*s)) (U (32*s)) dG (D (32*s) u) 0 /\
        (forall theta, is_elliptic_system_test (U ((32*s)/4)) theta ->
          is_measure_integral L (real_total_integrand
            (fun x => Dphi (D (32*s) u x) (@current_map_differential R k l setT theta x))) 0%E) /\
        (forall x y, B (4*s) x -> B (2*s) y ->
          onorm (D (32*s) u x)+(32*s)*UZN 2%N (D2 (32*s) u y) <= Delta Gamma0 Gamma2 Gamma8*tilt) /\
        (Delta Gamma0 Gamma2 Gamma8*tilt <= Delta Gamma0 Gamma2 Gamma8*eps <= Lambda) /\
        (forall x, B (4*s) x -> onorm (D (32*s) u x) <= gamma/Num.sqrt (8*k%:R)) /\
        forall x, B (4*s) x -> N l (u x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16.
Proof.
have [kappa [Gamma0 [Gamma2 [Dphi [dG [hk [hG0 [hG2 [actual solve]]]]]]]]] :=
  mk2_9_12_comparison_solution_dirichlet_data.
exists kappa, Gamma0, Gamma2, Dphi, dG; split=> //; split=> //; split=> //; split=> //.
move=> s g Lambda Gamma8 tilt eps gamma cstar s0 L0 k cp_star small centred lip Gamma80 tilt_eps gradient eps_Lambda eps_slope.
have [u [Fg [smooth [trace [stationary [equation [derivatives [tol [slope [height _]]]]]]]]]] :=
  solve s g Lambda Gamma8 tilt eps gamma cstar s0 L0 k cp_star small centred lip Gamma80 tilt_eps gradient eps_Lambda eps_slope.
by exists u, Fg; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split.
Qed.

Corollary mk2_9_12_comparison_solution_from_7_6 :
  exists (kappa Gamma0 Gamma2 : R) (Dphi : H -> Hom H R^o),
    0 < kappa <= 1 /\ 0 < Gamma0 /\ 0 < Gamma2 /\
    (forall z, has_norm_differential NH NS setT Phi z (Dphi z)) /\
    forall s (g : E k -> E l) Lambda Gamma8 tilt eps gamma cstar,
      0 < s -> 0 <= Lambda -> Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 ->
      g 0 = 0 -> (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
      0 <= Gamma8 -> tilt <= eps ->
      (forall Fg, measure_almost_everywhere (mu (32*s))
        [set x : X | has_norm_differential (N k) (N l) setT g x (Fg x)] ->
        energy (32*s) Fg <= Gamma8*real_power (256*s) (k%:R/2)*tilt) ->
      Delta Gamma0 Gamma2 Gamma8*eps <= Lambda ->
      Delta Gamma0 Gamma2 Gamma8*eps <= gamma/Num.sqrt (8*k%:R) ->
      exists u : E k -> E l,
        norm_class_all_orders (hN k) (hN l) (U (32*s)) u /\
        (forall theta, is_elliptic_system_test (U ((32*s)/4)) theta ->
          is_measure_integral L (real_total_integrand
            (fun x => Dphi (D (32*s) u x) (@current_map_differential R k l setT theta x))) 0%E) /\
        (forall x y, B (4*s) x -> B (2*s) y ->
          onorm (D (32*s) u x)+(32*s)*UZN 2%N (D2 (32*s) u y) <= Delta Gamma0 Gamma2 Gamma8*tilt) /\
        (Delta Gamma0 Gamma2 Gamma8*tilt <= Delta Gamma0 Gamma2 Gamma8*eps <= Lambda) /\
        (forall x, B (4*s) x -> onorm (D (32*s) u x) <= gamma/Num.sqrt (8*k%:R)) /\
        forall x, B (4*s) x -> N l (u x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16.
Proof.
have [kappa [Gamma0 [Gamma2 [Dphi [dG [kappa_bound [Gamma00 [Gamma20 [actual solutions]]]]]]]]] :=
  mk2_9_12_comparison_solution_with_trace.
exists kappa, Gamma0, Gamma2, Dphi.
split=> //; split=> //; split=> //; split=> //.
move=> s g Lambda Gamma8 tilt eps gamma cstar s0 Lambda0 small_kappa cp_star small centred lip
  Gamma80 tilt_eps gradient eps_Lambda eps_slope.
have [u [Fg [smooth [_ [_ estimates]]]]] := solutions s g Lambda Gamma8 tilt eps gamma cstar
  s0 Lambda0 small_kappa cp_star small centred lip Gamma80 tilt_eps
  (fun Fg differential _ => gradient Fg differential) eps_Lambda eps_slope.
by exists u; split.
Qed.

End DecayComparisonSolution.
