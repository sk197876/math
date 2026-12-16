(** Kolasiński, Lemma 9.24. The preceding estimates apply to the
    same comparison solutions and the same supremum of tilt excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground
  MeasureRestriction TotalScalarLpUP SymmetricForms Distributions
  EllipticSystemForms RealPower ExtendedPositivePower EuclideanBallVolume MetricDensities
  MeasureUP MeasureAlmostUP MeasureSupport PartialFunctionUP MeasureBasic MeasureFiniteClosure RadonMeasureUP EuclideanClosedBallCompact EuclideanLebesgueCompactInner LipschitzUP LipschitzBasic EuclideanRectangularAdjoint.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement AllardLocalWeightRegularity.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement Lemma57HeightCoverNorm.
From MK2 Require Import EllipticOperators NegativeNorms DecayMeanComparisonStationaryFamily
  DecayCommonComparisonFamily DecayMeanComparisonStationaryFamily DecayHeightLocalComparison DecaySetupScalars DecayExcess
  Section8LemmaSetting Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate Section8HoleRegions
  DecayCommonComparisonAtScale DecayHeightLocalComparison DecayInterpolationMenne DecayActualLipschitzGradient
  HeightCylinderGeometry DecayHeightCommonFamily DecayComparisonExcessFamily DecayHeightRelativeComparison
  DecayHeightOmittedMass DecayHeightDefectCut DecayHeightTiltAgreement DecayRadialCutoff
  DecayComparisonSobolevRestriction DecayComparisonRestriction.
From Federer Require Import NormRegularity NormDifferentialUP NormDifferentialLocal NormRegularityOperations
  EuclideanHomOperator MeasurableFunctionUP PartialFunctionBasic.
From MK2 Require Import ComparisonLoneEstimate VectorSobolevTrace Section8FieldTiltMeasures DecayDirichletBallData AreaIntegrand Ellipticity.
From Menne2012 Require Import MultiplePointAverage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayVerticalHeight.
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
Theorem mk2_9_24_vertical_height :
  exists (kappa C Gamma0 : R) (Gamma : nat -> R) (K : R -> R) (dPhi dG : H -> Hom H R^o) (Hess : H -> Hessian),
    @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma K dPhi dG Hess /\
    (forall z, NH z <= kappa -> dPhi z = dG z) /\
    @mk2_9_23_comparison_integrand_differentials R k l dG Hess /\
    forall (M Lambda delta : R),
      (0 < l)%N -> (0 < Q)%N -> 1 <= M -> 0 < Lambda -> 0 < delta <= 1 ->
      exists eta8 eta : R, 0 < eta8 /\ 0 < eta /\
      forall (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l))
      (g : X m -> X l) (r0 gamma eps Gamma8 Gamma11 cstar : R) (Nb : nat),
      0 < r0 -> (2 <= m)%N -> mk2_8_2_projections T p q -> 0 < eps ->
      0 <= Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 -> 0 <= gamma <= 1 ->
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
      exists (v : R -> X m -> X l) (F : R -> X m -> H) (P : R -> X m -> GA),
        (forall r, 0 < r -> Solution Gamma0 Gamma dPhi dG r g (v r) (F r)) /\
        (forall r, 0 < r ->
          continuous (fun z : GB => (slo (proj z.2-proj (P r (p z.1))) : R^o)) /\
          (forall z, 0 <= slo (proj z.2-proj (P r (p z.1))) <= 1) /\
          forall x y, B m (r/2) x -> proj (P r x) y = y <->
            range (euclidean_rectangular_adjoint p+hom_comp (euclidean_rectangular_adjoint q) (Adv r v x)) y) /\
        forall (s lambda lambda0 upper_psi : R), 0 < s -> (2:R)^+18*s < r0 ->
          ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 ->
          lambda0 <= omega/2 -> lambda0 <= eta8*omega -> 0 < gamma <= eta ->
          (forall t, 0 < t <= (2:R)^+10*s -> Psi W T V p P t <= upper_psi) ->
          let xi := Xi W T V p P ((2:R)^+10*s) in
          let L := @mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s)) in
          0 <= L /\ L^+2 <= C2 Gamma11*s^+m*xi^+2 /\
          (phi W T s V p q (v ((32*s)%R)) <=
            (height_bound Gamma11 C K*(real_power lambda mR^-1+real_power lambda (- (1/2))*xi)*xi)%:E)%E.
Proof.
have [kappa [C [Gamma0 [Gamma [K [dPhi [dG [Hess [data [agree [integrand source]]]]]]]]]]] :=
  @mk2_9_24_height_of_common_family R k l Q.
exists kappa,C,Gamma0,Gamma,K,dPhi,dG,Hess; split=> //; split=> //; split=> //.
move=> M Lambda delta codim Q0 M1 Lambda_pos delta_range.
have [eta8 [eta [eta80 [eta0 h21]]]] := @mk2_9_24_relative_height_of_comparison R m l Q M Lambda delta
  (ltn0Sn k) codim Q0 M1 Lambda_pos delta_range.
exists eta8,eta; split=> //; split=> //.
move=> W V T p q g r0 gamma eps Gamma8 Gamma11 cstar Nb r00 dim frame eps0 Lambda_range cp_star small gamma_range g0 lip open_W integral_V stationary W_open4 finite_cut tilt_bound
  mu C0 bad A X0 f Theta centre f0 fits barycentre meas_X lip_f Gamma110 Lambda_half Lambda_Q
  holes gradient menne hole_est geometric Lambda_kappa eps_range eps_gamma eps_delta cone good hole_abs low_abs eL egamma.
have local_V := integral_V.1.
have Lambda0 := (andP Lambda_range).1.
have delta1 := (andP delta_range).2.
have W_two : B n (2*r0) `<=` W.
  move=> z near; apply: W_open4; apply: le_lt_trans near _.
  by rewrite ltr_pM2r ?ltr_nat.
have [_ [C0pos [G0 [Gpos [_ [close [Hess_lip [derivative [actual [origin _]]]]]]]]]] := data.
have [v [F [dirichlet compare]]] := source W V T p q g r0 Lambda delta gamma eps Gamma8 cstar r00 dim Q0 frame
  eps0 Lambda_range cp_star small gamma_range g0 lip open_W integral_V stationary W_open4 tilt_bound
  centre f0 fits barycentre meas_X lip_f Lambda_half Lambda_Q holes gradient eL egamma.
have [chi [D1 [D2 [c1 [c2 [_ plateau _ _ [smooth_chi [outside _]]]]]]]] := @mk2_9_2_radial_cutoff R m.
have [P tangent] := @mk2_9_11_tangent_field_of_comparison_family R m l T p q v chi frame smooth_chi plateau outside
  (fun t t0 => (dirichlet t t0).1).
exists v,F,P; split=> //; split=> //.
move=> s lambda lambda0 upper_psi s0 scale lower upper cap cap_eta gamma_eta psi_cap.
pose xi := Xi W T V p P ((2:R)^+10*s).
pose scale_r j := (2:R)^+j*s.
have positive j : 0 < scale_r j by rewrite /scale_r mulr_gt0 ?exprn_gt0 ?ltr0n.
have scale_le i j (ij : (i <= j)%N) : scale_r i <= scale_r j.
  exact (@ler_wpM2r R s (ltW s0) _ _ (ler_weXn2l (ler1n R 2) ij)).
have scale_lt j (j18 : (j <= 18)%N) : scale_r j < r0.
  exact (le_lt_trans (@scale_le j 18%N j18) scale).
have [xi_range psi_le] := @mk2_9_11_comparison_tilt_supremum_bounds R m l W V T p P (scale_r 10) upper_psi
  (positive 10) psi_cap.
have xi0 : 0 <= xi := (andP xi_range).1.
have psi_at j (j10 : (j <= 10)%N) : Psi W T V p P (scale_r j) <= xi.
  exact: (psi_le _ (andb_true_intro (conj (positive j) (@scale_le j 10%N j10)))).
have twice_s : scale_r 1 = 2*s by rewrite /scale_r expr1.
have psi_twice : Psi W T V p P (2*s) <= xi by rewrite -twice_s; exact: (@psi_at 1%N (isT : (1 <= 10)%N)).
have ball d t : O d t = [set x : X d | N d (x-0)<t].
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
have cfield t : 0 < t -> 256*t < r0 ->
  [ /\ is_metric_lipschitz_bound (B m (4*t)) (v (32*t)) Lambda,
    (forall x, B m (4*t) x -> Tr (Adv t v x) <= Lambda) &
    forall x, B m (4*t) x -> Tr (Adv t v x) <= gamma/Num.sqrt (8 * mR) ].
  move=> t0 near.
  have rpos : 0 < 32*t by rewrite mulr_gt0 ?ltr0n.
  have [_ [lips bound]] := @mk2_9_12_common_comparison_at_scale R k l Q W V T p f g (v (32*t)) (F (32*t))
    r0 t Lambda delta gamma eps Gamma8 cstar Gamma0 Gamma dPhi dG dim t0 near eps0 Lambda0 cp_star small
    (ltW G0) (ltW (Gpos 2%N)) origin g0 lip local_V stationary W_two tilt_bound gradient holes eL egamma (dirichlet _ rpos).
  by split=> // x hx; [exact: (bound x hx).1|exact: (bound x hx).2.1].
have small_s : s <= r0/8.
  have at_scale : 8*s < r0 by have h := @scale_lt 3%N (isT : (3 <= 18)%N); rewrite /scale_r -natrX in h.
  by rewrite ler_pdivlMr ?ltr0n // mulrC ltW.
have rad_s : 256*s < r0 by have h := @scale_lt 8%N (isT : (8 <= 18)%N); rewrite /scale_r -natrX in h.
have [lip_s _ _] := cfield s s0 rad_s.
have low := low_abs s (andb_true_intro (conj s0 small_s)).
have small_lambda : (6:R)^+m*eps <= lambda0.
  apply: le_trans _ (le_trans lower upper).
  by rewrite mulrDl lerDl mul1r ltW.
have half1 : (1/2:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
(* Apply the relative height comparison at scale s. *)
have rel := h21 gamma eps r0 lambda0 T p q W V f gamma_eta eps_gamma small_lambda cap_eta menne
  stationary fits lip_f good hole_abs s (v (32*s)) s0
  (ltac:(by move: rad_s; rewrite -natrX)) lip_s (le_trans Lambda_half half1).
have half10 : scale_r 10/2 = scale_r 9.
  have regroup : (2:R)^+10*s/2 = ((2:R)^+9*s)*2/2 by rewrite (exprS (2:R) 9); ring.
  by rewrite /scale_r regroup mulfK ?pnatr_eq0.
have half7 : scale_r 7/2 = scale_r 6.
  have regroup : (2:R)^+7*s/2 = ((2:R)^+6*s)*2/2 by rewrite (exprS (2:R) 6); ring.
  by rewrite /scale_r regroup mulfK ?pnatr_eq0.
have cmp6 : (64:R)*s = scale_r 6 by rewrite /scale_r -natrX.
have cmp7 : (128:R)*s = scale_r 7 by rewrite /scale_r -natrX.
have cmp10 : (1024:R)*s = scale_r 10 by rewrite /scale_r -natrX.
have p256 : (2:R)^+8 = 256 by rewrite -natrX.
have scale256 i : 256*scale_r i = scale_r (8+i)%N by rewrite -p256 /scale_r mulrA -exprD.
have large_fields j (j18 : (8+j <= 18)%N) : is_metric_lipschitz_bound (B m (4*scale_r j)) (v (32*scale_r j)) Lambda /\
  (forall x, B m (4*scale_r j) x -> Tr (Adv (scale_r j) v x) <= Lambda) /\
  (forall x, B m (4*scale_r j) x -> Tr (Adv (scale_r j) v x) <= gamma/Num.sqrt (8* mR)).
  have near : 256*scale_r j < r0 by rewrite scale256; exact: (@scale_lt _ j18).
  by have [li d cap_d] := cfield _ (positive j) near; split=> //; split.
have [_ [_ gamma10]] := @large_fields 10%N (isT : (8+10 <= 18)%N).
have norm_in t (t0 : 0 < t) : O m (4*t) `<=` U (32*t).
  move=> x near; move: near; rewrite ball => near.
  apply: lt_le_trans near _.
  by rewrite ler_pM2r ?ler_nat.
have on_domain t x : O m (4*t) x -> norm_domain_interior (N m) (O m (4*t)) x.
  by rewrite ball; exact: (@gt_ball_norm_domain_interior R m 0 (4*t) x).
have actual_v t (t0 : 0 < t) x : O m (4*t) x ->
    has_norm_differential (N m) (N l) (O m (4*t)) (v (32*t)) x (Adv t v x).
  move=> Ox.
  have big0 : 0 < 32*t by rewrite mulr_gt0 ?ltr0n.
  have smooth := (dirichlet _ big0).1.
  exact (@norm_differential_restrict R (E m) (E l) (N m) (N l) (U (32*t)) (O m (4*t)) (v (32*t)) x (Adv t v x)
    (@norm_in t t0) (on_domain t x Ox) (@current_map_differential_actual R m l (U (32*t)) (v (32*t)) smooth x (norm_in t t0 _ Ox))).
have smooth10 : norm_class_all_orders (GN m) (GN l) (O m (4*scale_r 10)) (v (32*scale_r 10)).
  move=> j.
  have pos : 0 < 32*scale_r 10 by rewrite mulr_gt0 ?ltr0n ?positive.
  exact (@norm_class_open_restriction R (E m) (E l) (N m) (N l) (GN m) (GN l)
    (U (32*scale_r 10)) (O m (4*scale_r 10)) (v (32*scale_r 10)) j
    (norm_in _ (positive 10)) (on_domain _) ((dirichlet _ pos).1 j)).
have gamma_nonnegative : 0 <= gamma/Num.sqrt (8* mR) by rewrite divr_ge0 ?sqrtr_ge0 ?(andP gamma_range).1.
have domain_lip10 := @mk2_9_22_comparison_lipschitz_from_derivative R m l (32*scale_r 10) (4*scale_r 10)
  (gamma/Num.sqrt (8* mR)) (v (32*scale_r 10))
  (ltac:(by rewrite ltr_pM2r ?ltr_nat ?positive)) gamma_nonnegative
  ((dirichlet _ (mulr_gt0 (ltr0n R 32) (positive 10))).1) gamma10.
have gamma_lip10 x y : O m (4*scale_r 10) x -> O m (4*scale_r 10) y ->
    N l (v (32*scale_r 10) x-v (32*scale_r 10) y) <=
      (Num.sqrt (8* mR))^-1*gamma*N m (x-y).
  move=> hx hy.
  have h := domain_lip10.2 x y (ltW hx) (ltW hy).
  by rewrite !inner_metric_distanceE [gamma/(Num.sqrt _)]mulrC in h.
have num8 : (8:R) = (2:R)^+3 by rewrite -natrX.
have midpoint : (8:R)*scale_r 6 = scale_r 10/2.
  by rewrite half10 num8 /scale_r mulrA -exprD.
have base_radius : (64:R)*scale_r 6 = 4*scale_r 10.
  rewrite -cmp6 -cmp10; ring.
have comparable_cylinder : cyl T (8*scale_r 6) (8*scale_r 6) `<=` W.
  move=> z inside; apply: W_open4.
  have h := @mk2_8_2_s_cylinder_in_ball R n m T 1 (8*scale_r 6) (lexx _)
    (ltW (mulr_gt0 (ltr0n R 8) (positive 6))) z (ltac:(by rewrite mul1r)).
  apply: le_lt_trans h _.
  have half_bound : 8*scale_r 6 <= r0 by rewrite midpoint half10; exact: ltW (@scale_lt 9%N (isT : (9 <= 18)%N)).
  apply: le_lt_trans (@ler_wpM2l R 2 (ler0n R 2) _ _ half_bound) _.
  by rewrite ltr_pM2r ?ltr_nat.
have [cont10 [_ tangent10]] := tangent _ (positive 10).
(* The omitted mass uses the tilt at the largest comparison scale. *)
have tilt10 := @psi_at 10%N (isT : (10 <= 10)%N).
rewrite /mk2_9_11_comparison_tilt -base_radius -midpoint in tilt10.
have small_mass := @mk2_9_24_omitted_mass_from_same_tilt R m l Nb Q W V T p q f (v (32*scale_r 10))
  s r0 Lambda delta gamma Gamma11 xi (Adv (scale_r 10) v) (P (scale_r 10))
  dim s0 scale delta1 local_V stationary comparable_cylinder frame hole_est holes geometric
  (ltac:(by rewrite base_radius; exact: smooth10))
  (ltac:(by rewrite base_radius; exact: actual_v _ (positive 10)))
  (ltac:(by rewrite base_radius; exact: gamma_lip10))
  (ltac:(by rewrite midpoint; exact: tangent10)) cont10 tilt10.
pose cut := cyl T (64*s) (delta*(64*s)) `&` [set z : X n | N m (p z)<64*s].
pose omitted := measure_restrict mu (~` (A `&` (fun z : X n => (p z : X m)) @^-1` X0)) cut.
have mass_cut : (Leb (O m (64*s) `\` X0)+omitted <= (C1 Gamma11*(s^+m*xi^+2))%:E)%E.
  have printed : (C1 Gamma11*s^+m)*xi^+2 = C1 Gamma11*(s^+m*xi^+2) by ring.
  rewrite /omitted /cut cmp6 /scale_r -printed.
  exact small_mass.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have meas_U : measure_measurable Leb (O m (64*s)).
  by rewrite ball; exact: (@gt_ball_lebesgue_measurable R m 0 (64*s)).
have finite_U : (Leb (O m (64*s)) < +oo)%E.
  apply: le_lt_trans (@measure_mono R (X m) Leb measure_Leb (O m (64*s)) (B m (64*s)) (fun x hx => ltW hx)) _.
  exact: (@radon_compact_finite R (X m) Leb (@euclidean_lebesgue_radon R m) (B m (64*s))
    (@euclidean_closed_metric_ball_compact R m 0 (64*s))).
have s_in : B m s `<=` O m (64*s).
  move=> x near; apply: le_lt_trans near _.
  by rewrite -[s in s < _]mul1r ltr_pM2r ?ltr1n.
have relative_hole : (Leb (B m s `\` X0) <= (C1 Gamma11*s^+m*xi^+2)%:E)%E.
  have printed : (C1 Gamma11*s^+m)*xi^+2 = C1 Gamma11*(s^+m*xi^+2) by ring.
  rewrite printed; apply: le_trans _ mass_cut.
  apply: le_trans (@measure_mono R (X m) Leb measure_Leb (B m s `\` X0) (O m (64*s) `\` X0)
    (fun x hx => conj (s_in x hx.1) hx.2)) _.
  have measure_omitted := @measure_restrict_is_measure R (X n) mu
    (@allard_local_weight_is_measure R n m W V local_V) (~` (A `&` (fun z : X n => (p z : X m)) @^-1` X0)).
  have h := leeD (lexx (Leb (O m (64*s) `\` X0))) (measure_nonnegative measure_omitted cut).
  rewrite adde0 in h.
  exact h.
have menne_constant0 : 0 <= Num.max 1 GammaM by rewrite le_max ler01.
have volume_factor0 : 0 <= ((2:R)^+9)^+m by rewrite !exprn_ge0 ?ler0n.
have C10 : 0 <= C1 Gamma11.
  exact: (mulr_ge0 (ler0n R 3) (mulr_ge0 (mulr_ge0 volume_factor0 menne_constant0) Gamma110)).
have C20 : 0 <= C2 Gamma11.
  by apply: addr_ge0; rewrite !mulr_ge0 ?exprn_ge0 ?ler0n ?C10.
have lip_g : is_metric_lipschitz_bound setT g 1.
  split=> // x y _ _; rewrite !inner_metric_distanceE mul1r.
  have enlarge := @ler_wpM2r R (N m (x-y)) (inner_norm_nonnegative (IP m) (x-y)) Lambda 1
    (le_trans Lambda_half half1).
  rewrite mul1r in enlarge.
  exact: le_trans (lip x y) enlarge.
have half_le (t : R) (t0 : 0 < t) : t/2 <= t.
  rewrite ler_pdivrMr ?ltr0n // [t*2]mulrC.
  by rewrite -{1}(mul1r t) ler_pM2r ?ler1n.
have bigger (t a : R) (t0 : 0 < t) (a1 : 1 <= a) : t <= a*t.
  by rewrite -{1}(mul1r t) ler_pM2r.
have global_U t j (choose : j = 7%N \/ j = 10%N) : t = scale_r j -> 64*s <= t/2.
  move=> ->; have [->|->] := choose.
  - by rewrite half7 cmp6.
  rewrite half10 cmp6; exact: (@scale_le 6%N 9%N (isT : (6 <= 9)%N)).
have restrict_v t (t0 : 0 < t) (nested : 64*s <= 32*t) :=
  let main := dirichlet (32*t) (mulr_gt0 (ltr0n R 32) t0) in
  @mk2_9_23_restrict_smooth_comparison R m l (v (32*t)) dG (32*t) (64*s) nested
    main.1 main.2.2.1 main.2.2.2.2.1.
have inside64 x : O m (64*s) x -> norm_domain_interior (N m) (O m (64*s)) x.
  by rewrite ball; exact: (@gt_ball_norm_domain_interior R m 0 (64*s) x).
have transport_action (D : X m -> H) S (h : forall x, S x -> norm_domain_interior (N m) S x) :
  S = U (64*s) -> (@mk2_6_2_L_action R m l S h S dG D 0 <-> Act (64*s) dG D 0).
  by move=> e; subst S; have -> : h = hU (64*s) by apply: Prop_irrelevance.
have large_data t (choose : t = scale_r 7 \/ t = scale_r 10) :
    [ /\ (forall x, O m (4*t) x -> has_norm_differential (N m) (N l) (O m (4*t)) (v (32*t)) x (Adv t v x)),
      (forall x, O m (64*s) x -> Tr (Adv t v x) <= 1/2),
      (forall x y, O m (64*s) x -> proj (P t x) y = y <->
        range (euclidean_rectangular_adjoint p+hom_comp (euclidean_rectangular_adjoint q) (Adv t v x)) y),
      is_measure_measurable_function (measure0 (64*s)) (partial_function_total (fun x => (Adv t v x : Hd))) &
      continuous (fun z : GB => (slo (proj z.2-proj (P t (p z.1))) : R^o)) /\
      (forall z, 0 <= slo (proj z.2-proj (P t (p z.1))) <= 1) /\ Psi W T V p P t <= xi ].
  have [j [j10 ->]] : exists j, (j = 7%N \/ j = 10%N) /\ t = scale_r j.
    have [->|->] := choose.
    - by exists 7%N; split; [left|].
    by exists 10%N; split; [right|].
  have j18 : (8+j <= 18)%N by have [->|->] := j10.
  have range_t := @global_U (scale_r j) j j10 erefl.
  have [_ [slope _]] := @large_fields j j18.
  have [cont [range_P graph_P]] := tangent _ (positive j).
  have half_in : B m (scale_r j/2) `<=` B m (4*scale_r j).
    move=> x near.
    exact: (le_trans near (le_trans (half_le _ (positive j)) (bigger _ _ (positive j) (ler1n R 4)))).
  have smaller : O m (64*s) `<=` B m (scale_r j/2) by move=> x near; exact: le_trans (ltW near) range_t.
  have radius : 64*s <= 32*scale_r j.
    exact: (le_trans range_t (le_trans (half_le _ (positive j)) (bigger _ _ (positive j) (ler1n R 32)))).
  have measured := (restrict_v _ (positive j) radius).1.2.1.
  constructor; first exact: actual_v _ (positive j).
  - exact: (fun x near => le_trans (slope x (half_in x (smaller x near))) Lambda_half).
  - exact: (fun x y near => graph_P x y (smaller x near)).
  - by rewrite ball; exact: measured.
  split=> //; split=> //.
  apply: psi_at.
  by have [->|->] := j10.
have homogeneous : @mk2_6_2_L_action R m l (O m (64*s)) inside64 (O m (64*s)) dG (Adv (scale_r 10) v) 0.
  apply/(transport_action _ _ _ (ball m (64*s))).2.
  have bound : 64*s <= 32*scale_r 10.
    rewrite cmp6; apply: le_trans (@scale_le 6%N 10%N (isT : (6 <= 10)%N)) _.
    exact: (bigger _ _ (positive 10) (ler1n R 32)).
  exact: (restrict_v _ (positive 10) bound).2.1.
have [_ [tol_range _]] := svalP (cid (@mk2_6_14_lone_nonlinear_comparison R k l)).
have tol : 0 <= close_eps < 1.
  rewrite (ltW (andP tol_range).1).
  apply: le_lt_trans (andP tol_range).2 _.
  by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have fibre_average x : X0 x -> g x = menne_multiple_point_average (f x) := barycentre.1 x.
(* The defect and energy use the same local cut and comparison fields. *)
have [energy [squared [bounded defect]]] :=
  @mk2_9_24_energy_and_defect_of_local_cut R k l Q T p q W V A s r0 eps delta kappa Lambda xi (C1 Gamma11) C close_eps inside64
  dPhi dG Hess g (fun t => v (32*t)) (fun t => Adv t v) P Q0 r00 frame
  (andb_true_intro (conj (positive 18) scale)) eps_range eps_delta delta1 open_W integral_V W_open4 finite_cut stationary
  (fun z mem => mem.1) fits cone meas_U finite_U meas_X mass_cut C10 (ltW C0pos)
  (andb_true_intro (conj Lambda0 Lambda_half)) Lambda_kappa fibre_average lip_g
  homogeneous tol origin close Hess_lip derivative actual agree centre f0 lip_f.2 large_data.
have scale_a : (32:R)*scale_r 7 = 4096*s by rewrite -cmp7; ring.
rewrite scale_a ball in squared.
have defect_same (S : DD (64*s)) : Act (64*s) dG (Dg g) S ->
    ((s^-m)%:E * Neg ((64*s)%R) S <= (C3 Gamma11 C*xi^+2)%:E)%E.
  have transport (A0 : set (X m)) (h : forall x, A0 x -> norm_domain_interior (N m) A0 x) : A0 = U (64*s) ->
    (forall S0 : @distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) A0 h,
      @mk2_6_2_L_action R m l A0 h A0 dG (Dg g) S0 ->
      ((s^-m)%:E * @mk2_6_6_negative_norm R m l A0 h 0 +oo S0 <= (C3 Gamma11 C*xi^+2)%:E)%E) ->
    Act (64*s) dG (Dg g) S -> ((s^-m)%:E * Neg ((64*s)%R) S <= (C3 Gamma11 C*xi^+2)%:E)%E.
    move=> e; subst A0.
    have -> : h = hU (64*s) by apply: Prop_irrelevance.
    move=> bound action.
    exact (bound S action).
  exact (transport _ _ (ball m (64*s)) defect).
have psi_bound (G : X m -> GA) :
  (forall x y, B m s x -> proj (G x) y = y <->
    range (euclidean_rectangular_adjoint p+hom_comp (euclidean_rectangular_adjoint q) (Du (64*s) (v (64*s)) x)) y) ->
  fine (psi W T s V p G) <= xi.
  move=> graph_G.
  have size : (32:R)*(2*s) = 64*s by ring.
  have half : (2:R)*s/2 = s by rewrite mulrAC mulfV ?pnatr_eq0 ?mul1r.
  have eight : (4:R)*(2*s) = 8*s by ring.
  have [cont [_ fixed]] := tangent (2*s) (mulr_gt0 (ltr0n R 2) s0).
  rewrite size half in fixed.
  have same := @mk2_9_24_psi_of_same_tangent R m l W V T p q s (O m (8*s)) (P (2*s)) G frame
    (fun x y near => iff_trans (graph_G x y near) (iff_sym (fixed x y near))).
  rewrite same.
  have h := psi_twice.
  by rewrite /mk2_9_11_comparison_tilt half eight in h.
exact: (compare s lambda lambda0 xi (C1 Gamma11) (C2 Gamma11) (C3 Gamma11 C) energy
  s0 scale lower upper cap (hole_abs s (andb_true_intro (conj s0 small_s))) low psi_bound rel
  xi0 C10 C20 relative_hole squared bounded defect_same).
Qed.

End DecayVerticalHeight.
