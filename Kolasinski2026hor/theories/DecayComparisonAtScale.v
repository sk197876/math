(** Kolasiński, Lemmas 9.12 and 9.13. The stationary tilt
    gives the energy of the fixed barycentric boundary data.
    Solve the comparison problem and cut off the same solution
    to obtain the graph used in the decay argument. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom EuclideanHomInnerCharts
  InnerMetric InnerNorm HilbertFormCompactness MetricSubsetBackground MetricClosedBalls CoveringFamilyUP
  RealNormUP NormRegularity NormDifferentialUP NormHigherDifferentialUP CurrentMapDifferential EuclideanHomOperator
  RegularityStatement ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  EuclideanRectangularAdjoint HoQualitative ExtendedRealBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardFiniteMeanCurvature AllardCompactnessStatement.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From MK2 Require Import AreaIntegrand EllipticOperators VectorSobolevTrace Section8LemmaSetting
  Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate DecaySetupScalars DecayRadialCutoff
  HeightCylinderGeometry HeightCurvatureBound DecayComparisonFrame DecayExcess DecayComparisonCutoff
  DecayComparisonSolution DecayComparisonGraphFromEstimates DecayComparisonStationaryEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonAtScale.
Variables (R : realType) (m l Q : nat).
Local Notation k := m.+1.
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (Hom (E k) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation U r := (@metric_open_ball R (X k) (0:X k) r).
Local Notation B r := (@metric_closed_ball R (X k) (0:X k) r).
Local Notation Bn r := (@metric_closed_ball R (X n) (0:X n) r).
Local Notation hU r := (@ho_open_ball_interior R k (0:X k) r).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation QQ := (menne_multiple_point_space (X l) Q).
Local Notation onorm := (@euclidean_operator_norm R k l).
Local Notation UZN j := (@ContinuousMultilinear.norm R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E k) R^o (N k) abs (hN k) hAbs).
Local Notation D r u := (@current_map_differential R k l (U r) u).
Local Notation D2 r u := (@regularity_jet R k (E l) _ (IP l) (U r) u 2%N).
Local Notation cp := (@mk2_9_2_pinning_constant R k).
Local Notation Delta Gamma0 Gamma2 Gamma8 := (@mk2_9_2_comparison_derivative_constant R k Gamma0 Gamma2 Gamma8).

Theorem mk2_9_12_9_13_stationary_comparison_at_scale :
  exists (kappa Gamma0 Gamma2 c1 c2 : R) (dG : H -> Hom H R^o) (chi : E k -> R^o),
    0 < kappa <= 1 /\ 0 < Gamma0 /\ 0 < Gamma2 /\ 0 <= c1 /\ 0 <= c2 /\
  forall (W : set (X n)) (V : set (Loc W) -> \bar R) (T : projection_grassmann R n k)
    (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (f : E k -> QQ) (g : E k -> E l)
    (r s Lambda delta gamma epsilon Gamma8 : R),
    (2 <= k)%N -> 0 < s -> 256*s < r -> 0 < epsilon -> 0 <= Lambda <= kappa ->
    let cstar := (1+c1+c2)*(3+cp) in
    cstar*Lambda <= 1/16 -> mk2_8_2_projections T p q ->
    g 0 = 0 -> (forall x y, N l (g x-g y) <= Lambda*N k (x-y)) ->
    allard_local_varifold V -> @allard_local_total_first_variation R n k W V W = 0%E ->
    Bn (2*r) `<=` W ->
    (forall rho, 0 < rho <= 2*r ->
      (mk2_squared_tilt T (allard_local_to_ambient V) (Bn rho) <=
        ((((2:R)^+k*2)^-1*epsilon^+2)*rho^+k)%:E)%E) ->
    @mk2_8_2_t_conclusion R k l Gamma8 Q Lambda delta gamma r r%:E T p W V f g ->
    let mu := local_varifold_weight V in
    let C := menne_cylinder T (0%R:X n) r r%:E in
    let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n k W V)
      (menne_local_tilt T V) C r gamma in
    let X0 := @mk2_8_2_X R k l mu p (C `\` bad) Q in
    @mk2_8_2_s_hypotheses R k l Q Lambda delta r T mu X0 f ->
    Delta Gamma0 Gamma2 Gamma8*epsilon <= Lambda ->
    Delta Gamma0 Gamma2 Gamma8*epsilon <= gamma/Num.sqrt (8*k%:R) ->
    let tau := fine (@mk2_9_8_tau R k l W T (0%R:X n) (256*s) V) in
    exists (u : E k -> E l) (Fg : X k -> H) (Dv : E k -> H) (D2v : E k -> Hom (E k) H),
      let v := @mk2_9_11_comparison_cutoff R k l s chi u in
      let M := (fun x : X k => (euclidean_rectangular_adjoint p x+euclidean_rectangular_adjoint q (v x) : X n)) @` setT in
      let cyl := @mk2_closed_cylinder R n k T (0:X n) s s in
      norm_class_all_orders (hN k) (hN l) (U (32*s)) u /\
      @mk2_6_16_vector_w1p_zero_trace R k l (U (32*s)) (hU (32*s)) 2
        (fun x => u x-g x) (fun x => D (32*s) u x-Fg x) /\
      @mk2_6_2_L_action R k l (U (32*s)) (hU (32*s)) (U (32*s)) dG (D (32*s) u) 0 /\
      (forall x y, B (4*s) x -> B (2*s) y ->
        onorm (D (32*s) u x)+(32*s)*UZN 2%N (D2 (32*s) u y) <= Delta Gamma0 Gamma2 Gamma8*tau) /\
      (forall x, B (4*s) x -> onorm (D (32*s) u x) <= gamma/Num.sqrt (8*k%:R)) /\
      (forall x, B (4*s) x -> N l (u x) <= cp*Lambda*s /\ cp*Lambda*s <= s/16) /\
      (forall x, has_norm_differential (N k) (N l) setT v x (Dv x)) /\
      (forall x, has_norm_differential (N k) onorm setT Dv x (D2v x)) /\
      (forall x, N l (v x) <= s/16) /\
      (forall x a, N l (Dv x a) <= cstar*Lambda*N k a) /\
      (forall x a b, N l (D2v x a b) <= (cstar*Lambda/s)*(N k a*N k b)) /\
      ((16*s)%:E <= federer1959_reach M)%E /\
      (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E /\
      (forall z, M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) /\
      forall z, cyl z ->
        [ /\ federer1959_unp M z,
          (federer1959_distance M z <= (17*s/16)%:E)%E &
          N k (p (federer1959_nearest_point M z)) < 3*s/2 ].
Proof.
have [kappa [Gamma0 [Gamma2 [Dphi [dG [kappa_range [Gamma00 [Gamma20 [Dphi_derivative solve]]]]]]]]] :=
  @mk2_9_12_comparison_solution_with_trace R m l.
have [chi [F [G [c1 [c2 [range plateau _ _ [smooth_chi [outside [first_chi second_chi sup1 sup2 _]]]]]]]]] :=
  @mk2_9_2_radial_cutoff R k.
have first_bound x : ZN 1%N (F x) <= c1.
  rewrite -lee_fin -sup1; apply: extended_real_sup_upper; by exists x.
have second_bound x : ZN 2%N (G x) <= c2.
  rewrite -lee_fin -sup2; apply: extended_real_sup_upper; by exists x.
have first0 := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm hAbs
  (@ContinuousMultilinear.laws R 1%N (E k) R^o (N k) abs (hN k) hAbs)).1 (F 0).
have second0 := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm hAbs
  (@ContinuousMultilinear.laws R 2%N (E k) R^o (N k) abs (hN k) hAbs)).1 (G 0).
have c10 := le_trans first0 (first_bound 0).
have c20 := le_trans second0 (second_bound 0).
have cp0 := ltW (@mk2_9_2_pinning_constant_positive R k).
exists kappa, Gamma0, Gamma2, c1, c2, dG, chi; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> W V T p q f g r s Lambda delta gamma epsilon Gamma8 dim s0 scale epsilon0 /andP[Lambda0 Lambda_k]
  cstar small_frame frame g0 g_lip is_V stationary included tilt_bound gradient mu C bad X0 holes eLambda eGamma tau.
have cp_star : cp <= cstar by rewrite /cstar; nra.
have Gamma80 : 0 <= Gamma8 := le_trans ler01 gradient.1.
have [tau_range energy] := @mk2_9_12_stationary_comparison_gradient_energy R k l Q W V T p f g
  Gamma8 Lambda delta gamma r s epsilon dim s0 scale epsilon0 is_V stationary included tilt_bound gradient holes.
have [u [Fg [smooth [trace [equation_G [equation_area [derivatives [tol [slope height]]]]]]]]] :=
  solve s g Lambda Gamma8 tau epsilon gamma cstar s0 Lambda0 Lambda_k cp_star small_frame g0 g_lip Gamma80
    (andP tau_range).2 energy eLambda eGamma.
have [_ [_ [orth [split_z [jp [iq [pi0 [_ plane]]]]]]]] := mk2_9_2_comparison_frame frame.
have [j_orth [i_orth _]] := mk2_9_2_comparison_frame frame.
have derivative_bound x y : B (4*s) x -> B (2*s) y ->
    onorm (D (32*s) u x)+(32*s)*UZN 2%N (D2 (32*s) u y) <= Lambda.
  move=> hx hy; apply: le_trans (derivatives x y hx hy) _.
  by have /andP[h1 h2] := tol; exact: le_trans h1 h2.
have [Dv [D2v graph]] := @mk2_9_13_comparison_graph_from_decay_estimates R k l p q T
  s c1 c2 cp Lambda u chi F G Dphi s0 cp0 c10 c20 Lambda0 small_frame j_orth i_orth orth split_z
  jp iq pi0 plane smooth_chi smooth plateau outside range first_chi second_chi first_bound second_bound
  (fun x hx=> (height x hx).1) derivative_bound Dphi_derivative equation_area.
by exists u, Fg, Dv, D2v; split=> //; split=> //; split=> //; split=> //; split=> //; split.
Qed.

End ComparisonAtScale.
