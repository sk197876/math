(** Kolasiński, Lemma 9.22. Apply the interpolation estimate to the
    canonical approximation and to the comparison solutions of 9.12
    at s and 2s. The right hand side uses the local excess psi(2s). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormDifferentialUP
  EuclideanHomOperator EuclideanRectangularAdjoint MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground
  MeasureAlmostUP MeasureUP MeasureRestriction MetricDensities TotalScalarLpFiniteSeminorm PartialFunctionUP
  RealPower LipschitzUP LipschitzBasic SubmanifoldCompactChartExistence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement
  AllardLocalIntegralCut AllardMonotonicityLemma AllardMonotonicityDensity AllardLocalWeightRegularity AllardRectifiableSeries.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement ProjectionPairGeometry.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import AreaIntegrand DecaySetupScalars DecayRadialCutoff DecayExcess DecayDirichletBallData
  DecayInterpolationComparisonPair DecayInterpolationCanonicalGeometry DecayInterpolationLocalComparison DecayInterpolationMenne
  Section8LemmaSetting Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate Section8HoleRegions
  HeightCylinderGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInterpolation.
Variables (R : realType) (k l Q : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation proj F := (set_val (F : GA) : Hom (E n) (E n)).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation Delta Gamma0 Gamma2 Gamma8 := (@mk2_9_2_comparison_derivative_constant R m Gamma0 Gamma2 Gamma8).
Local Notation U r := [set x : X m | N m (x-0) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation DData t := (@mk2_9_22_dirichlet_comparison_data R m l (U t) (hU t)).
Local Notation B d r := (@metric_closed_ball R (X d) 0 r).
Local Notation O d r := (@metric_open_ball R (X d) 0 r).
Local Notation cyl T s t := (@mk2_closed_cylinder R n m T (0:X n) s t).
Local Notation Du r u := (@current_map_differential R m l (U r) u).
Local Notation Phi := (@mk2_7_2_area_integrand R m l).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mR := (m%:R:R).
Local Notation lp S p := (finite_total_scalar_lp_norm (measure_restrict Leb S) (p:R)%:E).
Local Notation height f v := (fun x : X m => menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation psi W T s V p P := (@mk2_9_8_psi R m l W T (0:X n) s V p (O m (8*s)) P).

Theorem mk2_9_22_interpolation_of_comparison_pair
    (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l))
    (g v w : X m -> X l) (G Dg : X m -> H) (dG : H -> Hom H R^o)
    (r s Lambda gamma eps lambda lambda0 : R) :
  (2 <= m)%N -> (0 < Q)%N -> 0 < s -> s <= r -> 0 < eps ->
  0 <= Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 ->
  ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 -> lambda0 <= omega/2 ->
  mk2_8_2_projections T p q -> open W -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m W V W = 0%E -> O n (4*r) `<=` W ->
  let mu := local_varifold_weight V in
  let C := menne_cylinder T (0:X n) r r%:E in
  let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n m W V)
    (menne_local_tilt T V) C r gamma in
  let A := C `\` bad in
  let X0 := @mk2_8_2_X R m l mu p A Q in
  let f := @menne_3_15_f R m l mu p q A Q in
  let Theta := [set z : X n | partial_function_graph (metric_density m mu) z (Q%:R:R)%:E] in
  X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
  mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g ->
  measure_measurable Leb X0 -> is_metric_lipschitz_bound X0 f Lambda ->
  is_metric_lipschitz_bound setT g Lambda ->
  (Leb (B m s `\` X0) <= ((6:R)^+m*eps*s^+m)%:E)%E ->
  (mu (cyl T s r `\` Theta) <= (eps*s^+m)%:E)%E ->
  DData (32*s) g v G dG -> DData (64*s) g w Dg dG ->
  is_metric_lipschitz_bound (B m (2*s)) v Lambda ->
  is_metric_lipschitz_bound (B m (2*s)) w Lambda ->
  (forall x, B m (8*s) x -> @euclidean_operator_norm R m l (Du (64*s) w x) <= Lambda) ->
  exists P : X m -> GA,
    (forall x y, B m s x -> proj (P x) y=y <->
      range (euclidean_rectangular_adjoint p+hom_comp (euclidean_rectangular_adjoint q) (Du (64*s) w x)) y) /\
    real_power s (-((mR+2)/2))*lp (B m s `&` X0) 2 (height f v) <=
      4*Q%:R*(@mk2_9_22_interpolation_constant R m)*
      (real_power lambda mR^-1*(real_power s (-(mR/2))*Num.sqrt (fine (Leb (B m s `\` X0))) +
        fine (psi W T s V p P)+real_power s (-(mR/2))*lp (O m (32*s)) 2 (fun x => NH (Dg x-Du (64*s) w x))) +
       real_power lambda (-(1/2))*(real_power s (-mR-1)*
        (lp (O m s) 1 (fun x => N l (g x-v x))+lp (O m s) 1 (fun x => N l (g x-w x))))).
Proof.
move=> dim Q0 s0 sr eps0 small_Lambda Lambda_Q min_lambda lambda_range lambda_cap frame open_W integral_V stationary W_big
  mu C bad A X0 f Theta centre f0 fits barycentre measured lip_f lip_g holes low data_s data_large lip_v lip_w slope_w.
have local_V := integral_V.1.
have r0 := lt_le_trans s0 sr.
pose K := B n (3*r).
have compact_K := @euclidean_inner_closed_ball_compact R n 0 (3*r).
have K_W : K `<=` W.
  move=> z near; apply: W_big; apply: le_lt_trans near _.
  by rewrite ltr_pM2r ?ltr_nat.
have two_inner : B n (2*r) `<=` interior K.
  move=> z near.
  have inside : O n (3*r) z.
    apply: le_lt_trans near _; by rewrite ltr_pM2r ?ltr_nat.
  change (nbhs z K).
  apply: (@filterS (X n) (nbhs z) (nbhs_filter z) (O n (3*r)) K (fun x qx => ltW qx)).
  exact: (open_nbhs_nbhs (conj (metric_open_ball_open (0:X n) (3*r)) inside)).
have cylinder_in t h : 0 <= t -> t <= r -> h <= r -> cyl T t h `<=` B n (2*r).
  move=> _ tr hr z [zt zh].
  have inserted : cyl T r ((1:R)*r) z by rewrite mul1r; split; [exact: le_trans zt tr|exact: le_trans zh hr].
  exact: (@mk2_8_2_s_cylinder_in_ball R n m T 1 r (lexx _) (ltW r0) z inserted).
have A_cyl : A `<=` C by move=> z [].
have A_K : A `<=` interior K.
  have same : C=cyl T r r.
    apply/seteqP; split=> z; rewrite /C /menne_cylinder /mk2_closed_cylinder /mkset lee_fin
      (linB (hom_eval_linear _)) hom_of_linearE; by [].
  exact: subset_trans (ltac:(by rewrite -same) : A `<=` cyl T r r)
    (subset_trans (cylinder_in r r (ltW r0) (lexx _) (lexx _)) two_inner).
have thin_K : cyl T s r `<=` interior K := subset_trans (cylinder_in s r (ltW s0) sr (lexx _)) two_inner.
have C_K : cyl T s s `<=` K := subset_trans (cylinder_in s s (ltW s0) sr sr)
  (subset_trans two_inner (@interior_subset (X n) K)).
have integral_cut := @allard_local_integral_cut R n m W V K open_W compact_K K_W integral_V.
have rectifiable_cut := integral_varifold_rectifiable integral_cut.
have finite_K : (mu K < +oo)%E.
  apply: (@allard_local_weight_compact_finite R n m W V K open_W local_V _ compact_K K_W).
  move=> S _ S_W.
  by rewrite (@allard_stationary_local_zero R n m W V S local_V stationary S_W) ltry.
have [omitted [B0 [D [u [domains [lips [support [count ordered]]]]]]]] :=
  @mk2_9_22_geometry_of_canonical_approximation R m l Q W K V T p q A r s eps Lambda g
    r0 (andP small_Lambda).1 Q0 frame rectifiable_cut A_K A_cyl fits barycentre finite_K thin_K measured lip_f holes low.
have bound_C n0 : s <= n0 -> B m s `<=` B m n0 by move=> sn x near; exact: le_trans near sn.
have s8 : s <= 8*s by rewrite -[s in s <= _]mul1r ler_pM2r ?ler1n.
have [chi [D1 [D2 [c1 [c2 [_ plateau _ _ [smooth [outside _]]]]]]]] := @mk2_9_2_radial_cutoff R m.
have [P [tangent estimate]] := @mk2_9_22_interpolation_for_local_varifold R k l Q J T p q s eps lambda lambda0 Lambda W K X0 V
  B0 D u f g v w G Dg chi dG dim Q0 s0 eps0 min_lambda lambda_range lambda_cap frame local_V compact_K K_W C_K rectifiable_cut
  small_Lambda Lambda_Q centre f0 measured omitted lip_f
  (metric_lipschitz_bound_restrict (subsetT X0) lip_g) lip_v lip_w domains lips support count ordered smooth plateau outside data_s data_large
  (fun x near => slope_w x (bound_C (8*s) s8 x near)).
by exists P; split.
Qed.

Theorem mk2_9_22_interpolation :
  exists (kappa Gamma0 Gamma2 : R) (Dphi dG : H -> Hom H R^o),
    0 < kappa <= 1 /\ 0 < Gamma0 /\ 0 < Gamma2 /\
    (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT Phi z (Dphi z)) /\
    forall (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l))
      (g : X m -> X l) (r s Lambda delta gamma eps Gamma8 cstar lambda lambda0 : R),
      (2 <= m)%N -> (0 < Q)%N -> 0 < s -> 512*s < r -> 0 < eps ->
      0 <= Lambda <= kappa -> Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 -> cp <= cstar -> cstar*Lambda <= 1/16 ->
      ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 -> lambda0 <= omega/2 ->
      mk2_8_2_projections T p q -> open W -> is_local_integral_varifold V ->
      @allard_local_total_first_variation R n m W V W = 0%E -> O n (4*r) `<=` W ->
      (forall rho, 0 < rho <= 2*r ->
        (mk2_squared_tilt T (allard_local_to_ambient V) (B n rho) <=
          ((((2:R)^+m*2)^-1*eps^+2)*rho^+m)%:E)%E) ->
      let mu := local_varifold_weight V in
      let C := menne_cylinder T (0:X n) r r%:E in
      let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n m W V)
        (menne_local_tilt T V) C r gamma in
      let A := C `\` bad in
      let X0 := @mk2_8_2_X R m l mu p A Q in
      let f := @menne_3_15_f R m l mu p q A Q in
      let Theta := [set z : X n | partial_function_graph (metric_density m mu) z (Q%:R:R)%:E] in
      X0 0 -> f 0=menne_repeated_point Q (0:X l) -> g 0=0 ->
      mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g ->
      measure_measurable Leb X0 -> is_metric_lipschitz_bound X0 f Lambda ->
      is_metric_lipschitz_bound setT g Lambda ->
      @mk2_8_2_s_hypotheses R m l Q Lambda delta r T mu X0 f ->
      @mk2_8_2_t_conclusion R m l Gamma8 Q Lambda delta gamma r r%:E T p W V f g ->
      (Leb (B m s `\` X0) <= ((6:R)^+m*eps*s^+m)%:E)%E ->
      (mu (cyl T s r `\` Theta) <= (eps*s^+m)%:E)%E ->
      Delta Gamma0 Gamma2 Gamma8*eps <= Lambda -> Delta Gamma0 Gamma2 Gamma8*eps <= gamma/Num.sqrt (8 * m%:R) ->
      exists (v w : X m -> X l) (G Dg : X m -> H) (P : X m -> GA),
        DData (32*s) g v G dG /\ DData (64*s) g w Dg dG /\
        (forall x y, B m s x -> proj (P x) y=y <->
          range (euclidean_rectangular_adjoint p+hom_comp (euclidean_rectangular_adjoint q) (Du (64*s) w x)) y) /\
        real_power s (-((mR+2)/2))*lp (B m s `&` X0) 2 (height f v) <=
          4*Q%:R*(@mk2_9_22_interpolation_constant R m)*
          (real_power lambda mR^-1*(real_power s (-(mR/2))*Num.sqrt (fine (Leb (B m s `\` X0))) +
            fine (psi W T s V p P)+real_power s (-(mR/2))*lp (O m (32*s)) 2 (fun x => NH (Dg x-Du (64*s) w x))) +
           real_power lambda (-(1/2))*(real_power s (-mR-1)*
            (lp (O m s) 1 (fun x => N l (g x-v x))+lp (O m s) 1 (fun x => N l (g x-w x))))).
Proof.
have [kappa [Gamma0 [Gamma2 [Dphi [dG [kappa_range [G0 [G2 [actual compare]]]]]]]]] := @mk2_9_22_stationary_comparison_pair R k l Q.
exists kappa, Gamma0, Gamma2, Dphi, dG; split=> //; split=> //; split=> //; split=> //.
move=> W V T p q g r s Lambda delta gamma eps Gamma8 cstar lambda lambda0 dim Q0 s0 scale eps0 range_Lambda
  Lambda_half Lambda_Q cp_star small min_lambda lambda_range lambda_cap frame open_W integral_V stationary W_big tilt_bound
  mu C bad A X0 f Theta centre f0 g0 fits barycentre measured lip_f lip_g hole_data gradient holes low eps_Lambda eps_gamma.
have positive : 0 < 512*s by rewrite mulr_gt0 ?ltr0n.
have r0 := lt_trans positive scale.
have sr : s <= r.
  apply: le_trans _ (ltW scale).
  by rewrite -[s in s <= _]mul1r ler_pM2r ?ler1n.
have local_V := integral_V.1.
have two_W : B n (2*r) `<=` W.
  move=> z near; apply: W_big; apply: le_lt_trans near _.
  by rewrite ltr_pM2r ?ltr_nat.
have ordinary_lip x y : N l (g x-g y) <= Lambda*N m (x-y).
  have h := lip_g.2 x y Logic.I Logic.I.
  by rewrite !inner_metric_distanceE in h.
have [v [w [G [Dg [data_s [data_large [lip_v [lip_w slope_w]]]]]]]] := compare W V T p f g r s Lambda delta gamma eps Gamma8 cstar
  dim s0 scale eps0 range_Lambda cp_star small g0 ordinary_lip local_V stationary two_W tilt_bound gradient hole_data eps_Lambda eps_gamma.
have small_v : B m (2*s) `<=` B m (4*s) by move=> x near; apply: le_trans near _; rewrite ler_pM2r ?ler_nat.
have small_w : B m (2*s) `<=` B m (8*s) by move=> x near; apply: le_trans near _; rewrite ler_pM2r ?ler_nat.
have [P [tangent estimate]] := @mk2_9_22_interpolation_of_comparison_pair W V T p q g v w G Dg dG r s Lambda gamma eps lambda lambda0
  dim Q0 s0 sr eps0 (andb_true_intro (conj (andP range_Lambda).1 Lambda_half)) Lambda_Q min_lambda lambda_range lambda_cap
  frame open_W integral_V stationary W_big centre f0 fits barycentre measured lip_f lip_g holes low data_s data_large
  (metric_lipschitz_bound_restrict small_v lip_v) (metric_lipschitz_bound_restrict small_w lip_w) slope_w.
by exists v,w,G,Dg,P; split=> //; split=> //; split.
Qed.

End DecayInterpolation.
