(** Kolasiński, Theorem 9.25 from the centred comparison setup.
    Use the same solutions and tangent comparisons throughout the
    pointwise inequalities and the supremum argument. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground
  MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm SymmetricForms Distributions
  EllipticSystemForms RealPower ExtendedPositivePower EuclideanBallVolume MetricDensities
  MeasureUP MeasureAlmostUP MeasureSupport PartialFunctionUP MeasureBasic MeasureFiniteClosure RadonMeasureUP EuclideanClosedBallCompact EuclideanLebesgueCompactInner LipschitzUP LipschitzBasic EuclideanRectangularAdjoint.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement AllardLocalWeightRegularity.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement Lemma57HeightCoverNorm.
From MK2 Require Import EllipticOperators NegativeNorms DecayMeanComparisonStationaryFamily
  DecayCommonComparisonFamily DecayHeightLocalComparison DecaySetupScalars DecayExcess
  Section8LemmaSetting Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate Section8HoleRegions
  DecayCommonComparisonAtScale DecayHeightLocalComparison DecayInterpolationMenne DecayActualLipschitzGradient
  HeightCylinderGeometry DecayHeightCommonFamily DecayComparisonExcessFamily DecayHeightRelativeComparison
  DecayHeightOmittedMass DecayHeightDefectCut DecayHeightTiltAgreement DecayRadialCutoff
  DecayComparisonSobolevRestriction DecayComparisonRestriction.
From Federer Require Import NormRegularity NormDifferentialUP NormDifferentialLocal NormRegularityOperations
  EuclideanHomOperator RegularityStatement ContinuousMultilinearSealed ContinuousMultilinearNorm MeasurableFunctionUP PartialFunctionBasic.
From MK2 Require Import ComparisonLoneEstimate VectorSobolevTrace Section8FieldTiltMeasures DecayDirichletBallData AreaIntegrand Ellipticity.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import DecayVerticalHeight DecayComparisonCutoff DecayCommonComparisonGraph
  DecayCommonComparisonDerivatives DecayComparisonExcessAtScale DecayComparisonExcessSupremum
  ComparisonSmoothGraph DecayContractionParameters DecaySupremum DecayApproximationSetup
  DecayComparisonGeometryData.
From Federer Require Import FiniteInnerSmoothSubmanifoldUP ExtendedRealOrderTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInComparisonSetup.
Variables (R : realType) (k l Q : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm HP).
Local Notation Hessian := (S_m H R^o 2).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation Delta Gamma0 Gamma Gamma8 := (@mk2_9_2_comparison_derivative_constant R m Gamma0 (Gamma 2%N) Gamma8).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation B d r := (@metric_closed_ball R (X d) 0 r).
Local Notation O d r := (@metric_open_ball R (X d) 0 r).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation DD r := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) (U r) (hU r)).
Local Notation Act r := (@mk2_6_2_L_action R m l (U r) (hU r) (U r)).
Local Notation Neg r := (@mk2_6_6_negative_norm R m l (U r) (hU r) 0 +oo).
Local Notation Solution Gamma0 Gamma dPhi dG r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r)).

Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mR := (m%:R:R).
Local Notation C4 := (@menne2012_5_7_8_height_constant R m*Q%:R).
Local Notation C5 := (4*Q%:R*(@mk2_9_22_interpolation_constant R m)).
Local Notation cyl T t h := (@mk2_closed_cylinder R n m T (0:X n) t h).
Local Notation phi W T s V p q u := (@mk2_9_8_phi R m l W T (0:X n) s V p q (O m (4*s)) u).
Local Notation psi W T s V p P := (@mk2_9_8_psi R m l W T (0:X n) s V p (O m (8*s)) P).
Local Notation Adv r v := (@current_map_differential R m l (U (32*r)) (v (32*r))).
Local Notation Tr := (@euclidean_operator_norm R m l).
Local Notation second_jet_norm t v y :=
  (@ContinuousMultilinear.norm R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l)
    (@regularity_jet R m (E l) _ (IP l) (U (32*t)) (v (32*t)) 2%N y)).
Local Notation measure0 r := (measure_restrict Leb (O m r)).
Local Notation Hd := (inner_metric_space HP).
Local Notation slo := (@euclidean_operator_norm R n n).
Local Notation close_eps := (sval (cid (@mk2_6_14_lone_nonlinear_comparison R k l))).
Local Notation GammaM := (menne2012_gamma7 R m Q).
Local Notation C1 Gamma := (3*(((2:R)^+9)^+m*Num.max 1 GammaM*Gamma)).
Local Notation C2 Gamma := ((2:R)^+(9 * m + 3)%N* mR*Q%:R+8* mR*C1 Gamma).
Local Notation C3 Gamma C := (C2 Gamma*C+7* mR*C1 Gamma).
Local Notation C6 C K := (64*K C*Num.max 1 (17*C)).
Local Notation height_bound Gamma C K :=
  (C4*(C5+1)*Num.max (Num.sqrt (C1 Gamma)+1+3*Num.sqrt (C2 Gamma)) (2*C6 C K*(C3 Gamma C+C2 Gamma))).
Local Notation Xi W T V p P := (@mk2_9_11_comparison_tilt_supremum R m l W V T p P).
Local Notation Psi W T V p P := (@mk2_9_11_comparison_tilt R m l W V T p P).
Local Notation Dg g := (@mk2_9_19_total_lipschitz_gradient R m l g).

Local Notation CHT := (@mk2_9_2_height_tilt_constant R n m).
Local Notation Cpsi G0 G G8 := (@mk2_9_2_height_constant R m Q (Delta G0 G G8)).
Local Notation beta W T s V M := (@mk2_9_8_beta R m l W T (0:X n) s V M).
Local Notation zeta beta := (@mk2_9_25_decay_supremum R beta).
Local Notation graph p q u := ((fun x : X m =>
  (euclidean_rectangular_adjoint p x+euclidean_rectangular_adjoint q (u x) : X n)) @` setT).

Theorem mk2_9_25_decay_in_comparison_setup (contraction : R) :
  0 < contraction < 1 ->
  exists (kappa C Gamma0 cstar : R) (Gamma : nat -> R) (K : R -> R) (chi : X m -> R^o)
    (dPhi dG : H -> Hom H R^o) (Hess : H -> Hessian),
    0 < kappa <= 1 /\ 0 < C /\ 0 < Gamma0 /\ (forall j, 0 < Gamma j) /\ 0 < K C /\ cp <= cstar /\
    @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma K dPhi dG Hess /\
    @mk2_9_23_comparison_integrand_differentials R k l dG Hess /\
    forall (M Lambda delta : R),
      (0 < l)%N -> (0 < Q)%N -> 1 <= M -> 0 < Lambda -> 0 < delta <= 1 ->
      exists eta8 eta : R, 0 < eta8 /\ 0 < eta /\
      forall (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l))
      (g : X m -> X l) (r0 gamma eps Gamma8 Gamma11 lambda lambda0 : R) (Nb : nat),
      0 < r0 -> (2 <= m)%N -> mk2_8_2_projections T p q -> 0 < eps ->
      0 <= Lambda <= kappa -> cstar*Lambda <= 1/16 -> 0 <= gamma <= 1 ->
      g 0 = 0 -> (forall x y, N l (g x-g y) <= Lambda*N m (x-y)) ->
      open W -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m W V W = 0%E ->
      O n (4*r0) `<=` W -> (local_varifold_weight V (O n (4*r0)) < +oo)%E ->
      (forall rho, 0 < rho <= 2*r0 ->
        (mk2_squared_tilt T (allard_local_to_ambient V) (B n rho) <=
          ((((2:R)^+m*2)^-1*eps^+2)*rho^+m)%:E)%E) ->
      let mu := local_varifold_weight V in
      let C0 := menne_cylinder T (0:X n) r0 r0%:E in
      let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n m W V)
        (menne_local_tilt T V) C0 r0 gamma in
      let A := C0 `\` bad in
      let X0 := @mk2_8_2_X R m l mu p A Q in
      let f := @menne_3_15_f R m l mu p q A Q in
      let Theta := [set z : X n | partial_function_graph (metric_density m mu) z (Q%:R:R)%:E] in
      X0 0 -> f 0 = menne_repeated_point Q (0:X l) ->
      mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g -> measure_measurable Leb X0 ->
      is_metric_lipschitz_bound X0 f Lambda -> 0 <= Gamma11 -> Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 ->
      @mk2_8_2_s_hypotheses R m l Q Lambda delta r0 T mu X0 f ->
      @mk2_8_2_t_conclusion R m l Gamma8 Q Lambda delta gamma r0 r0%:E T p W V f g ->
      mk2_8_2_data Q M delta r0 r0%:E T p q V ->
      @mk2_8_2_s_conclusion R m l Nb Q Lambda delta gamma r0 r0%:E T p W V f ->
      @mk2_8_2_u_conclusion R m l Gamma11 gamma r0 r0%:E T p q W V ->
      Lambda <= kappa/(Num.sqrt mR) -> 0 <= eps <= 1/8 -> eps <= gamma -> eps <= 2*delta ->
      (forall z, measure_support mu z -> N n z < 4*r0 -> N l (q z) <= eps*N n z/4) ->
      measure_almost_everywhere mu [set z | C0 z ->
        (menne_local_tilt T V (@metric_open_ball R (X n) z (2*r0)) <=
          eps%:E*mu (@metric_open_ball R (X n) z (2*r0)))%E /\
        forall t, 0 < t < 2*r0 -> ((omega*t^+m)%:E <= mu (@metric_closed_ball R (X n) z t))%E] ->
      (forall t : R, 0 < t <= r0/8 -> (Leb (B m t `\` X0) <= ((6:R)^+m*eps*t^+m)%:E)%E) ->
      (forall t : R, 0 < t <= r0/8 -> (mu (cyl T t r0 `\` Theta) <= (eps*t^+m)%:E)%E) ->
      Delta Gamma0 Gamma Gamma8*eps <= Lambda -> Delta Gamma0 Gamma Gamma8*eps <= gamma/Num.sqrt (8 * m%:R) ->
      ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 ->
      lambda0 <= omega/2 -> lambda0 <= eta8*omega -> 0 < gamma <= eta ->
      height_bound Gamma11 C K*CHT*real_power lambda mR^-1 <= contraction/2 ->
      height_bound Gamma11 C K*CHT*real_power lambda (- (1/2))*Cpsi Gamma0 Gamma Gamma8*eps <= contraction/2 ->
      (forall t, 0 < t -> (2:R)^+8*t < r0 ->
        (mu (cyl T t t) <= (2*Q%:R*omega*(4*t)^+m)%:E)%E) ->
      exists (r : R) (v : R -> X m -> X l) (F : R -> X m -> H) (P : R -> X m -> GA),
        let M s := graph p q (@mk2_9_11_comparison_cutoff R m l s chi (v (32*s))) in
        let zeta_s := zeta (fun s => fine (beta W T s V (M s))) in
        r = Num.min 1 (r0/(2:R)^+20) /\ 0 < r <= 1 /\
        (forall s, 0 < s < r ->
          norm_class_all_orders (GN m) (GN l) setT (@mk2_9_11_comparison_cutoff R m l s chi (v (32*s))) /\
          @is_euclidean_smooth_submanifold R n m (M s) /\ beta W T s V (M s) \is a fin_num) /\
        (exists b, forall s, 0 < s < r -> zeta_s s <= b) /\
        (forall s, 0 < (2:R)^+20*s < r -> zeta_s s <= contraction*zeta_s ((2:R)^+20*s)) /\
        (forall t, 0 < t -> Solution Gamma0 Gamma dPhi dG t g (v t) (F t)) /\
        (forall t, 0 < t < r -> forall x y, B m (4*t) x -> B m (2*t) y ->
          Tr (Adv t v x)+(32*t)*second_jet_norm t v y <= Lambda) /\
        (forall t, 0 < t < r ->
          (forall x, B m (4*t) x -> N l (v (32*t) x) <= cp*Lambda*t) /\
          finite_total_scalar_lp_norm (measure_restrict Leb (U (32*t))) (2:R)%:E
            (fun x => NH (F (32*t) x)) <= Gamma8*real_power (256*t) (mR/2)*eps) /\
        (forall s, 0 < (2:R)^+10*s < r ->
          let t := (2:R)^+10*s in
          let xi := Xi W T V p P t in
          let E := @mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s)) in
          0 <= xi <= CHT*zeta_s t /\ 0 <= E /\ E^+2 <= C2 Gamma11*s^+m*xi^+2) /\
        forall s, 0 < s < r ->
          @mk2_9_13_comparison_geometry R m l T p s (v (32*s))
            (@mk2_9_11_comparison_cutoff R m l s chi (v (32*s))) (M s) /\
          fine (beta W T s V (M s)) <= zeta_s s.
Proof.
move=> contraction_range.
have [kappa [C [Gamma0 [Gamma [K [dPhi [dG [Hess [data [agree [integrand height_setup]]]]]]]]]]] :=
  @mk2_9_24_vertical_height R k l Q.
have [cstar [chi [cp_star [cutoff_data make_graph]]]] := @mk2_9_13_cutoff_graph_of_common_solution R m l.
have [kappa_range [Cpos [G0 [Gpos [Kpos [_ [_ [_ [area_derivative [origin _]]]]]]]]]] := data.
exists kappa,C,Gamma0,cstar,Gamma,K,chi,dPhi,dG,Hess;
  split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> M Lambda delta codim Q0 M1 Lambda_pos delta_range.
have [eta8 [eta [eta80 [eta0 height_local]]]] := height_setup M Lambda delta codim Q0 M1 Lambda_pos delta_range.
exists eta8,eta; split=> //; split=> //.
move=> W V T p q g r0 gamma eps Gamma8 Gamma11 lambda lambda0 Nb r00 dim frame eps0 Lambda_range small
  gamma_range g0 lip open_W integral_V stationary W_open4 finite_cut tilt_bound mu C0 bad A0 X0 f Theta centre f0 fits barycentre
  meas_X lip_f Gamma110 Lambda_half Lambda_Q holes gradient menne hole_est geometric
  Lambda_kappa eps_range eps_gamma eps_delta cone good hole_abs low_abs eL egamma
  lower upper cap cap_eta gamma_eta first second mass_at_scale.
have [v [F [P [dirichlet [P_data height]]]]] := height_local W V T p q g r0 gamma eps Gamma8 Gamma11 cstar Nb
  r00 dim frame eps0 Lambda_range cp_star small gamma_range g0 lip open_W integral_V stationary W_open4 finite_cut tilt_bound
  centre f0 fits barycentre meas_X lip_f Gamma110 Lambda_half Lambda_Q holes gradient menne hole_est geometric
  Lambda_kappa eps_range eps_gamma eps_delta cone good hole_abs low_abs eL egamma.
pose cpsi := Cpsi Gamma0 Gamma Gamma8.
pose A t := O m (4*t).
pose vcut t := @mk2_9_11_comparison_cutoff R m l t chi (v (32*t)).
pose graphs t := graph p q (vcut t).
pose bE t := beta W T t V (graphs t).
pose pE t := phi W T t V p q (v (32*t)).
pose b t := fine (bE t).
pose ph t := fine (pE t).
pose Xi_t := Xi W T V p P.
pose Psi_t := Psi W T V p P.
pose Bheight := (17/16)*Num.sqrt (2*Q%:R*omega*4^+m).
have W_two : B n (2*r0) `<=` W.
  move=> z near; apply: W_open4; apply: le_lt_trans near _.
  by rewrite ltr_pM2r ?ltr_nat.
have Delta0 : 0 <= Delta Gamma0 Gamma Gamma8.
  have G80 := le_trans ler01 gradient.1.
  rewrite /mk2_9_2_comparison_derivative_constant.
  exact: mulr_ge0 (mulr_ge0 (real_power_nonnegative _ _) (addr_ge0 (ltW G0) (ltW (Gpos 2%N)))) G80.
have CHT0 : 0 < CHT.
  rewrite /mk2_9_2_height_tilt_constant.
  apply: mulr_gt0; first exact: real_power_strictly_positive (ltr0n R 2).
  apply: addr_gt0 _ ltr01.
  by rewrite mulr_gt0 ?sqrtr_gt0 ?addr_gt0 ?ltr0n ?ler0n.
have norm_near (s : R) (s0 : 0 < s) : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
have derivative_bounds (t : R) (t0 : 0 < t) (t256 : 256*t < r0) :=
  @mk2_9_12_common_comparison_derivative_bounds R k l Q W V T p f g
    (v (32*t)) (F (32*t)) r0 t Lambda delta gamma eps Gamma8 cstar Gamma0 Gamma dPhi dG
    dim t0 t256 eps0 (andP Lambda_range).1 cp_star small (ltW G0) (ltW (Gpos 2%N))
    origin g0 lip integral_V.1 stationary W_two tilt_bound gradient holes eL egamma (dirichlet _ (norm_near t t0)).
have mixed_delta (t : R) (t0 : 0 < t) (t256 : 256*t < r0) x y :
    B m (4*t) x -> B m (2*t) y ->
    Tr (Adv t v x)+(32*t)*second_jet_norm t v y <= Delta Gamma0 Gamma Gamma8*eps.
  move=> Bx By.
  have [tau_range mixed _ _ _] := derivative_bounds t t0 t256.
  have t_cap := ler_wpM2l Delta0 (andP tau_range).2.
  exact (le_trans (mixed x y Bx By) t_cap).
have mixed_derivative (t : R) (t0 : 0 < t) (t256 : 256*t < r0) x y :
    B m (4*t) x -> B m (2*t) y -> Tr (Adv t v x)+(32*t)*second_jet_norm t v y <= Lambda.
  by move=> Bx By; exact (le_trans (mixed_delta t t0 t256 x y Bx By) eL).
have geometry (t : R) (t0 : 0 < t) (local : (2:R)^+8*t < r0) :
    norm_class_all_orders (GN m) (GN l) setT (vcut t) /\
    @is_euclidean_smooth_submanifold R n m (graphs t) /\
    [ /\ Psi_t t <= cpsi*eps,
      Psi_t t <= CHT*b t,
      (bE t <= pE t)%E,
      bE t \is a fin_num & b t <= Bheight ] /\
    @mk2_9_13_comparison_geometry R m l T p t (v (32*t)) (vcut t) (graphs t).
  have t256 : 256*t < r0 by move: local; rewrite -natrX.
  have pos := norm_near t t0.
  have [_ _ _ values _] := derivative_bounds t t0 t256.
  have mixed_cap := mixed_derivative t t0 t256.
  have main := dirichlet _ pos.
  have norm_ball (a : R) : O m a = U a.
    by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
  have area := main.2.2.2.2.2.2.2.1.
  rewrite norm_ball in area.
  have [sm [agree_cut [Dv [D2v [actual_cut [actual_D [value_cut [cut_slope [cut_hessian [reach [curvature [minimal nearest]]]]]]]]]]]] :=
    make_graph T p q t Lambda (v (32*t)) dPhi t0 (andP Lambda_range).1 small frame main.1
      (fun x Bx => (values x Bx).1) mixed_cap area_derivative area.
  have scaled_small : 0 <= cstar*Lambda <= 1/16.
    by rewrite small andbT mulr_ge0 ?(andP Lambda_range).1 //; exact: le_trans (ltW (@mk2_9_2_pinning_constant_positive R m)) cp_star.
  have half_pos : 0 < t/2 by rewrite divr_gt0 ?ltr0n.
  have dim_n : (0 < m < n)%N.
    apply/andP; split; first exact: ltn0Sn k.
    by rewrite /n -{1}(addn0 m) ltn_add2l.
  have small_t : t < r0.
    apply: le_lt_trans _ t256.
    by rewrite -{1}(mul1r t) ler_pM2r ?ler1n.
  have inside : cyl T (2*t) (2*t) `<=` W.
    move=> z near; apply: W_open4.
    have bound := @mk2_9_7_closed_cylinder_enclosing_ball R m l T (2*t) z near.
    have size : (2:R)*(2*t) = 4*t by ring.
    rewrite size in bound.
    apply: le_lt_trans bound _.
    by rewrite ltr_pM2l ?ltr0n.
  have half_le : t/2 <= t.
    have twice : t <= t*2 by rewrite -{1}(mulr1 t) ler_pM2l ?ler1n.
    by rewrite ler_pdivrMr ?ltr0n.
  have four_ge : t <= 4*t.
    by rewrite -{1}(mul1r t) ler_pM2r ?ler1n.
  have ball_in : B m (t/2) `<=` B m (4*t).
    move=> base_x near.
    change (is_true (mdist (0%R:X m) base_x <= t/2)) in near.
    change (is_true (mdist (0%R:X m) base_x <= 4*t)).
    exact (le_trans near (le_trans half_le four_ge)).
  have zero_B : B m (2*t) 0 by rewrite /metric_closed_ball /mkset mdistxx mulr_ge0 ?ler0n ?ltW.
  have raw_slope : forall base_point, B m (t/2) base_point ->
      Tr (Adv t v base_point) <= Delta Gamma0 Gamma Gamma8*eps.
    move=> base_point near.
    apply: le_trans _ (mixed_delta t t0 t256 base_point 0 (ball_in base_point near) zero_B).
    rewrite lerDl.
    have jet0 := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm (GN l)
      (@ContinuousMultilinear.laws R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l))).1
      (@regularity_jet R m (E l) _ (IP l) (U (32*t)) (v (32*t)) 2%N 0).
    exact: mulr_ge0 (ltW pos) jet0.
  have mass_small r : r = t \/ r = t/2 -> (mu (cyl T r r) <= (2*Q%:R*omega*(4*r)^+m)%:E)%E.
    move=> [->|->].
    - exact: mass_at_scale t t0 local.
    have half_scale := @ler_wpM2l R ((2:R)^+8) (exprn_ge0 8 (ler0n R 2)) (t/2) t half_le.
    exact (mass_at_scale (t/2) half_pos (le_lt_trans half_scale local)).
  have allowed_t : 0 < t <= 2*r0.
    apply/andP; split=> //.
    have le0 : t <= r0.
      apply: ltW (le_lt_trans _ t256).
      by rewrite -{1}(mul1r t) ler_pM2r ?ler1n.
    apply: le_trans le0 _.
    by rewrite -{1}(mul1r r0) ler_pM2r ?ler1n.
  split; first exact sm.
  split; first exact: (@mk2_10_13_smooth_graph_is_submanifold R m l T p q (vcut t) frame sm).
  split; last exact (conj agree_cut (conj reach nearest)).
  exact (@mk2_9_14_excesses_of_cutoff_comparison R m l Q W V T p q t eps (Delta Gamma0 Gamma Gamma8) (cstar*Lambda)
    (v (32*t)) (vcut t) Dv D2v (P t) dim_n t0 eps0 Delta0 scaled_small frame integral_V.1 stationary inside
    main.1 sm agree_cut actual_cut actual_D cut_slope cut_hessian raw_slope (P_data t t0).2.2 reach curvature minimal nearest
    mass_small (tilt_bound t allowed_t)).
have envelopes s (s0 : 0 < s) (local : (2:R)^+8*s < r0) :
    b s <= Bheight /\ 0 <= Xi_t s <= cpsi*eps /\ Xi_t s <= CHT*zeta b s.
  have nearby_bounds t (near : 0 < t <= s) :
      [ /\ Psi_t t <= cpsi*eps, Psi_t t <= CHT*b t, (bE t <= pE t)%E, bE t \is a fin_num & b t <= Bheight ].
    have lift := @ler_wpM2l R ((2:R)^+8) (exprn_ge0 8 (ler0n R 2)) t s (andP near).2.
    have loc_t := le_lt_trans lift local.
    exact (geometry t (andP near).1 loc_t).2.2.1.
  have upper_beta t (near : 0 < t <= s) : b t <= Bheight.
    by have [_ _ _ _ cap_beta] := nearby_bounds t near.
  have upper_psi t (near : 0 < t <= s) : Psi_t t <= cpsi*eps /\ Psi_t t <= CHT*b t.
    by have [left right _ _ _] := nearby_bounds t near.
  have [small_Xi [height_comp _]] := @mk2_9_25_bounds_on_comparison_suprema R m l W V T p P graphs s cpsi eps CHT Bheight
    s0 (ltW CHT0) upper_beta upper_psi.
  split; last by split.
  exact: upper_beta s (andb_true_intro (conj s0 (lexx _))).
have uniform_psi t (local : (2:R)^+8*t < r0) u : 0 < u <= t -> Psi_t u <= cpsi*eps.
  move=> /andP[u0 ut].
  have lift := @ler_wpM2l R ((2:R)^+8) (exprn_ge0 8 (ler0n R 2)) _ _ ut.
  have [small_u _ _ _ _] := (geometry u u0 (le_lt_trans lift local)).2.2.1.
  exact small_u.
have pointwise s (s0 : 0 < s) (scale18 : (2:R)^+18*s < r0) :
    b s <= ph s /\ ph s <= height_bound Gamma11 C K*(real_power lambda mR^-1+
      real_power lambda (- (1/2))*Xi_t ((2:R)^+10*s))*Xi_t ((2:R)^+10*s).
  have scale j : (j <= 18)%N -> (2:R)^+j*s < r0.
    move=> order; exact: le_lt_trans (ler_wpM2r (ltW s0) (ler_weXn2l (ler1n R 2) order)) scale18.
  have local_s := @scale 8%N (isT : (8 <= 18)%N).
  have local_10 : (2:R)^+8*((2:R)^+10*s) < r0 by rewrite mulrA -exprD.
  have [_ [_ raw_phi_upper]] := height s lambda lambda0 (cpsi*eps) s0 scale18 lower upper cap cap_eta gamma_eta
    (uniform_psi _ local_10).
  have phi_upper : (pE s <= (height_bound Gamma11 C K*(real_power lambda mR^-1+
      real_power lambda (- (1/2))*Xi_t ((2:R)^+10*s))*Xi_t ((2:R)^+10*s))%:E)%E := raw_phi_upper.
  have p0 : (0 <= pE s)%E := extended_positive_power_nonnegative _ _.
  have finite_p : pE s \is a fin_num by rewrite (ge0_fin_numE p0); exact: le_lt_trans phi_upper (ltry _).
  have [psi_small psi_height beta_le finite_b beta_upper] := (geometry s s0 local_s).2.2.1.
  split.
  - by move: beta_le; rewrite -(fineK finite_b) -(fineK finite_p) lee_fin.
  by move: phi_upper; rewrite -(fineK finite_p) lee_fin.
have C_height0 : 0 <= height_bound Gamma11 C K.
  have height0 := ltW (@menne2012_5_7_8_height_constant_positive R m).
  have interpolation0 := @mk2_9_22_interpolation_constant_nonnegative R m.
  have c4_nonnegative := mulr_ge0 height0 (ler0n R Q).
  have c5_nonnegative : 0 <= C5 := mulr_ge0 (mulr_ge0 (ler0n R 4) (ler0n R Q)) interpolation0.
  have first_term := addr_ge0 (addr_ge0 (sqrtr_ge0 (C1 Gamma11)) (@ler01 R))
    (mulr_ge0 (ler0n R 3) (sqrtr_ge0 (C2 Gamma11))).
  apply: mulr_ge0 (mulr_ge0 c4_nonnegative (addr_ge0 c5_nonnegative (@ler01 R))) _.
  by rewrite le_max first_term.
have step s (s0 : 0 < s) (local : (2:R)^+18*s < r0) :
    b s <= CHT^-1*contraction*Xi_t ((2:R)^+10*s).
  have t0 := mulr_gt0 (exprn_gt0 10 (ltr0n R 2)) s0.
  have tlocal : (2:R)^+8*((2:R)^+10*s) < r0 by rewrite mulrA -exprD.
  have [point height_bound_at_s] := pointwise s s0 local.
  exact: (@mk2_9_25_pointwise_height_contraction R m (height_bound Gamma11 C K)
    CHT cpsi contraction lambda eps _ _ _ C_height0 CHT0 (envelopes _ t0 tlocal).2.1
    first second point height_bound_at_s).
have [r [r_value [r_range [bounded decay]]]] := @mk2_9_25_decay_supremum_at_radius R b Xi_t r0 Bheight
  CHT contraction r00 CHT0 (andP contraction_range).1
  (fun s pos near => (envelopes s pos near).1) (fun s pos near => (envelopes s pos near).2.2) step.
have scale_r j t : (j <= 20)%N -> 0 < t < r -> (2:R)^+j*t < r0.
  move=> jt /andP[t0 tr].
  move: tr; rewrite r_value lt_min=> /andP[_ tr].
  apply: le_lt_trans _ _; first exact: (ler_wpM2r (ltW t0) (ler_weXn2l (ler1n R 2) jt)).
  by move: tr; rewrite ltr_pdivlMr ?exprn_gt0 ?ltr0n // mulrC.
exists r,v,F,P; split; first exact r_value.
split; first exact r_range.
split.
- move=> s /[dup] near /andP[s0 _].
  have [smooth_cut [smooth_manifold [[_ _ _ finite _] _]]] := geometry s s0 (@scale_r 8%N s (isT : (8 <= 20)%N) near).
  exact (conj smooth_cut (conj smooth_manifold finite)).
split; first exact bounded.
split; first exact decay.
split; first exact dirichlet.
split.
- move=> t /[dup] near /andP[t0 _].
  have t256 := @scale_r 8%N t (isT : (8 <= 20)%N) near.
  rewrite -natrX in t256.
  exact: mixed_derivative t t0 t256.
split.
- move=> t /[dup] near /andP[t0 _].
  have t256 := @scale_r 8%N t (isT : (8 <= 20)%N) near.
  rewrite -natrX in t256.
  have [_ _ _ pin energy] := derivative_bounds t t0 t256.
  by split=> // x near_x; exact: (pin x near_x).1.
split.
- move=> s /[dup] near /andP[t0 _] t xi E.
  have tlocal := @scale_r 8%N t (isT : (8 <= 20)%N) near.
  have s0 : 0 < s by move: t0; rewrite /t pmulr_rgt0 ?exprn_gt0 ?ltr0n.
  have slocal : (2:R)^+18*s < r0 by move: tlocal; rewrite /t mulrA -exprD.
  have [_ [xi_nonnegative xi_beta]] := envelopes t t0 tlocal.
  have [E0 [squared _]] := height s lambda lambda0 (cpsi*eps) s0 slocal lower upper cap cap_eta gamma_eta
    (uniform_psi t tlocal).
  split; last exact (conj E0 squared).
  by rewrite (andP xi_nonnegative).1 xi_beta.
move=> s /[dup] near /andP[s0 _].
have sm := geometry s s0 (@scale_r 8%N s (isT : (8 <= 20)%N) near).
split; first exact sm.2.2.2.
have beta_cap t : 0 < t <= s -> b t <= Bheight.
  move=> /andP[t0 ts].
  have tr : 0 < t < r by rewrite t0 (le_lt_trans ts (andP near).2).
  exact: (envelopes t t0 (@scale_r 8%N t (isT : (8 <= 20)%N) tr)).1.
have supremum := @mk2_9_25_decay_supremum_specification R b s Bheight s0 beta_cap.
exact: supremum.1 s (andb_true_intro (conj s0 (lexx _))).
Qed.

End DecayInComparisonSetup.
