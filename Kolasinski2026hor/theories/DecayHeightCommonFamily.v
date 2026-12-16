(** Kolasiński, Lemma 9.24. Keep the comparison family of 9.23
    when applying the vertical height estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm EuclideanHomInnerCharts HilbertFormCompactness RealNormUP
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential MetricSubsetBackground
  MeasureRestriction TotalScalarLpUP SymmetricForms Distributions
  EllipticSystemForms RealPower ExtendedPositivePower EuclideanBallVolume MetricDensities
  MeasureUP PartialFunctionUP MeasureBasic LipschitzUP LipschitzBasic EuclideanRectangularAdjoint.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement Lemma57HeightCoverNorm.
From MK2 Require Import EllipticOperators NegativeNorms DecayMeanComparisonStationaryFamily
  DecayCommonComparisonFamily DecaySetupScalars DecayExcess
  Section8LemmaSetting Section8GradientL2 Section8Lemma Section8TiltMeasures Section8HoleEstimate
  DecayCommonComparisonAtScale DecayHeightLocalComparison DecayInterpolationMenne DecayActualLipschitzGradient
  HeightCylinderGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightCommonFamily.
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
Theorem mk2_9_24_height_of_common_family :
  exists (kappa C Gamma0 : R) (Gamma : nat -> R) (K : R -> R) (dPhi dG : H -> Hom H R^o) (Hess : H -> Hessian),
    @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma K dPhi dG Hess /\
    (forall z, NH z <= kappa -> dPhi z=dG z) /\
    @mk2_9_23_comparison_integrand_differentials R k l dG Hess /\
    forall (W : set (X n)) (V : set (Loc W) -> \bar R) (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l))
      (g : X m -> X l) (r0 Lambda delta gamma eps Gamma8 cstar : R),
      0 < r0 -> (2 <= m)%N -> (0 < Q)%N -> mk2_8_2_projections T p q -> 0 < eps -> 0 <= Lambda <= kappa -> cp <= cstar -> cstar*Lambda <= 1/16 -> 0 <= gamma <= 1 ->
      g 0=0 -> (forall x y, N l (g x-g y) <= Lambda*N m (x-y)) ->
      open W -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m W V W = 0%E -> O n (4*r0) `<=` W ->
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
      X0 0 -> f 0=menne_repeated_point Q (0:X l) ->
      mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g -> measure_measurable Leb X0 ->
      is_metric_lipschitz_bound X0 f Lambda -> Lambda <= 1/2 -> Lambda <= (Q%:R)^-1 ->
      @mk2_8_2_s_hypotheses R m l Q Lambda delta r0 T mu X0 f ->
      @mk2_8_2_t_conclusion R m l Gamma8 Q Lambda delta gamma r0 r0%:E T p W V f g ->
      Delta Gamma0 Gamma Gamma8*eps <= Lambda -> Delta Gamma0 Gamma Gamma8*eps <= gamma/Num.sqrt (8 * m%:R) ->
      exists (v : R -> X m -> X l) (F : R -> X m -> H),
        (forall r, 0 < r -> Solution Gamma0 Gamma dPhi dG r g (v r) (F r)) /\
        forall s lambda lambda0 xi C1 C2 C3 energy, 0 < s -> (2:R)^+18*s < r0 ->
          ((6:R)^+m+1)*eps <= lambda -> lambda <= lambda0 -> lambda0 <= omega/2 ->
          let r := 32*s in let b := 64*s in let a := 4096*s in
          let h := fun x : X m => menne_matching_distance (f x) (menne_repeated_point Q (v r x)) in
          let base := measure_restrict Leb (B m s `&` X0) in
          let mass := Leb (B m s `\` X0) in
          let Dg := @mk2_9_19_total_lipschitz_gradient R m l g in
          (mass <= ((6:R)^+m*eps*s^+m)%:E)%E -> (mu (cyl T s r0 `\` Theta) <= (eps*s^+m)%:E)%E ->
          (forall P : X m -> GA, (forall x y, B m s x -> proj (P x) y=y <->
              range (euclidean_rectangular_adjoint p+hom_comp (euclidean_rectangular_adjoint q) (Du b (v b) x)) y) ->
            fine (psi W T s V p P) <= xi) ->
          (phi W T s V p q (v r) <= (C4*real_power s (- (m.+2%:R/2)))%:E *
            (total_scalar_lp_norm base (2:R)%:E h + extended_positive_power mass (1/2+mR^-1)))%E ->
          0 <= xi -> 0 <= C1 -> 0 <= C2 -> (mass <= (C1*s^+m*xi^+2)%:E)%E ->
          is_elliptic_gradient_square (U b) (fun x => Dg x-Du a (v a) x) energy ->
          energy <= C2*s^+m*xi^+2 ->
          (forall S : DD b, Act b dG Dg S -> ((s^-m)%:E * Neg b S <= (C3*xi^+2)%:E)%E) ->
          let C6 := 64*K C*Num.max 1 (17*C) in
          let bound := C4*(C5+1)*Num.max (Num.sqrt C1+1+3*Num.sqrt C2) (2*C6*(C3+C2)) in
          let L := @mk2_9_24_larger_comparison_gradient_norm R k l s (v a) (F a) in
          0 <= L /\ L^+2 <= C2*s^+m*xi^+2 /\
          (phi W T s V p q (v r) <=
            (bound*(real_power lambda mR^-1+real_power lambda (- (1/2))*xi)*xi)%:E)%E.
Proof.
have [kappa [C [Gamma0 [Gamma [K [dPhi [dG [Hess [data [agree [integrand source]]]]]]]]]]] :=
  @mk2_9_23_stationary_mean_comparison R k l Q.
exists kappa,C,Gamma0,Gamma,K,dPhi,dG,Hess; split=> //; split=> //; split=> //.
move=> W V T p q g r0 Lambda delta gamma eps Gamma8 cstar r00 dim Q0 frame eps0 Lambda_range cp_star small gamma_range
  g0 lip open_W integral_V stationary W_big tilt_bound mu C0 bad A X0 f Theta centre f0 fits barycentre
  meas_X lip_f Lambda_half Lambda_Q holes gradient eL egamma.
have local_V := integral_V.1.
have Lambda0 := (andP Lambda_range).1.
have two_W : B n (2*r0) `<=` W.
  move=> z near; apply: W_big; apply: le_lt_trans near _.
  by rewrite ltr_pM2r ?ltr_nat.
have lip_g : is_metric_lipschitz_bound setT g Lambda.
  split=> // x y _ _; by rewrite !inner_metric_distanceE; exact: lip.
have [v [F [dirichlet compare]]] := source W V T p f g r0 Lambda delta gamma eps Gamma8 cstar dim eps0 Lambda_range
  cp_star small gamma_range g0 lip local_V stationary two_W tilt_bound gradient holes eL egamma.
exists v,F; split=> //.
move=> s lambda lambda0 xi C1 C2 C3 energy s0 scale lower upper cap r b a height base mass Dg
  hole_mass low psi_bound relative_height xi0 C10 C20 omitted energy_square energy_bound defect.
have scale_le i j : (i <= j)%N -> (2:R)^+i*s <= (2:R)^+j*s.
  move=> ord; exact (@ler_wpM2r R s (ltW s0) _ _ (ler_weXn2l (ler1n R 2) ord)).
have smaller j : (j <= 18)%N -> (2:R)^+j*s < r0.
  move=> ord; exact (le_lt_trans (@scale_le j 18%N ord) scale).
have b0 : 0 < b by rewrite /b mulr_gt0 ?ltr0n.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have r0s : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have two_s0 : 0 < 2*s by rewrite mulr_gt0 ?ltr0n.
have sr0 : s <= r0.
  by have bound := @smaller 0%N (leq0n _); rewrite expr0 mul1r in bound; exact: ltW bound.
have rad_s : 256*s < r0 by have h := @smaller 8%N (isT : (8 <= 18)%N); rewrite -natrX in h.
have rad_b : 256*(2*s)<r0.
  have e : (256:R)*(2*s)=(2:R)^+9*s by rewrite -natrX; ring.
  by rewrite e; exact: (@smaller 9%N (isT : (9 <= 18)%N)).
have [_ [_ [G0 [Gpos [K0 [_ [_ [_ [_ [dG0 _]]]]]]]]]] := data.
have [Dir_s [lip_s slope_s]] := @mk2_9_12_common_comparison_at_scale R k l Q W V T p f g (v r) (F r)
  r0 s Lambda delta gamma eps Gamma8 cstar Gamma0 Gamma dPhi dG dim s0 rad_s eps0 Lambda0 cp_star small
  (ltW G0) (ltW (Gpos 2%N)) dG0 g0 lip local_V stationary two_W tilt_bound gradient holes eL egamma (dirichlet r r0s).
have radius : (32:R)*(2*s)=b by rewrite /b; ring.
have Dir_b0 : Solution Gamma0 Gamma dPhi dG (32*(2*s)) g (v b) (F b) by rewrite radius; exact: dirichlet b b0.
have [Dir_b [lip_b slope_b]] := @mk2_9_12_common_comparison_at_scale R k l Q W V T p f g (v b) (F b)
  r0 (2*s) Lambda delta gamma eps Gamma8 cstar Gamma0 Gamma dPhi dG dim two_s0 rad_b eps0 Lambda0 cp_star small
  (ltW G0) (ltW (Gpos 2%N)) dG0 g0 lip local_V stationary two_W tilt_bound gradient holes eL egamma Dir_b0.
have size : (4:R)*(2*s)=8*s by ring.
rewrite radius size in Dir_b lip_b slope_b.
have [S [act [finite [_ small_mean]]]] := compare s s s0 (@smaller 15%N (isT : (15 <= 18)%N)) (or_introl erefl).
have [S' [act' [_ [energy_compare large_mean]]]] :=
  compare s (2*s) s0 (@smaller 15%N (isT : (15 <= 18)%N)) (or_intror erefl).
rewrite radius in energy_compare large_mean.
have same := @mk2_6_2_L_unique R m l (U b) (hU b) (U b) dG (F a) S S' act act'.
rewrite -same in large_mean.
rewrite -(mulrA (64*K C*Num.max 1 (17*C)) (s^-m)) in small_mean large_mean.
have s4 : B m (2*s) `<=` B m (4*s) by move=> x near; apply: le_trans near _; rewrite ler_pM2r ?ler_nat.
have s8 : B m (2*s) `<=` B m (8*s) by move=> x near; apply: le_trans near _; rewrite ler_pM2r ?ler_nat.
have C60 : 0 <= 64*K C*Num.max 1 (17*C).
  apply: mulr_ge0 (mulr_ge0 (ler0n R 64) (ltW K0)) _.
  by apply: le_trans ler01 _; rewrite le_max lexx.
have large := dirichlet a a0.
exact (@mk2_9_24_vertical_height_from_comparisons R k l Q W V T p q r0 s gamma Lambda eps lambda lambda0 xi C1 C2 C3
  (64*K C*Num.max 1 (17*C)) g (v r) (v b) (v a) (F r) (F b) (F a) dG S energy dim Q0 s0 sr0 eps0
  (andb_true_intro (conj Lambda0 Lambda_half)) Lambda_Q lower upper cap frame open_W integral_V stationary W_big centre f0
  fits barycentre meas_X lip_f lip_g hole_mass low Dir_s Dir_b large.2.1 large.2.2.1 large.2.2.2.2.2.2.1
  (metric_lipschitz_bound_restrict s4 lip_s) (metric_lipschitz_bound_restrict s8 lip_b) (fun x hx => (slope_b x hx).1)
  psi_bound relative_height C10 C20 C60 xi0 omitted energy_square energy_bound defect act finite energy_compare small_mean large_mean).
Qed.

End DecayHeightCommonFamily.
