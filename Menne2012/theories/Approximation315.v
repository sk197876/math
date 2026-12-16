(** Menne (2010), Lemma 3.15, pp. 389–399. Choose the constants
    in the order of the proof and use the same full fibres and
    function for the seven conclusions. This assembly uses the
    fibre and coarea modules shared with Menne (2012), 3.14 and 5.7. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  RealPower RegularityHolderStep EuclideanBallVolume EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureSupport PartialFunctionUP MetricClosedBalls MetricDensities
  CoveringFamilyUP LipschitzUP LipschitzBasic TopologicalBorel.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardLocalWeightRegularity AllardCompactnessStatement.
From Menne2010 Require Import ApproximationStatement Approximation315ConeConstants Approximation315Smallness
  MultilayerStatements ConeLowerBoundStatement DensityLowerBoundPrerequisite
  MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope
  ConeLowerBound MultilayerVariableOffset MultilayerHeightEstimate.
From Menne2012 Require Import Approximation315Balls Approximation315Height Approximation315Graph
  Approximation315Function Approximation315Null Approximation315FibreEstimates Approximation315CylinderCoarea
  Approximation315HeightMass Approximation315PlaneHeight Approximation315TangentAll Lemma57Geometry
  ProjectionPairGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Definition menne_3_15_canonical_fibres (R : realType) : Prop :=
  @menne_3_15_with_conclusion R
    (fun n m Q Gamma6 lambda4 L delta1 delta4 delta5 a r h T pi sigma V epsilon epsilon1 =>
      let C := menne_cylinder T a r h in
      let U := menne_ball_union C (2*r) in
      let mu := local_varifold_weight V in
      let variation := @allard_local_total_first_variation R (n+m) n U V in
      let A := C `\` menne_3_15_bad_set mu variation (menne_local_tilt T V) C r epsilon1 in
      let H := menne_3_15_H mu variation (menne_local_tilt T V) C r epsilon delta5 in
      let Y := menne_3_15_Y mu pi A Q a r in
      let f := menne_3_15_f mu pi sigma A Q in
      let Leb := @euclidean_lebesgue_measure R n in
      exists Lf : R,
        Leb (@menne_3_15_N R n m pi U V A Q a r) = 0%E /\
        (forall W, W `<=` Y -> (mu (H `&` (pi @^-1` W)) <= (2*Q%:R : R)%:E*Leb W)%E) /\
        (forall y tau, Y y -> 0 < tau <= 4*lambda4*r ->
          (mu (\bigcup_(x in menne_3_15_positive_fibre mu pi A y) metric_closed_ball x tau) <=
            ((Q%:R+1)*euclidean_unit_ball_volume R n*tau^+n)%:E)%E) /\
        @menne_3_15_given_fibres R n m Q Gamma6 lambda4 L delta1 delta4 delta5 a r h T pi sigma V
          epsilon epsilon1 Y f Lf).

Theorem menne_3_15_canonical_fibres_of_multilayer_bounds (R : realType) :
  menne_3_2_statement R -> menne_3_11_statement R -> menne_3_12_statement R -> menne_3_15_canonical_fibres R.
Proof.
move=> theorem32 theorem311 theorem312 [//|n] _.
pose omega := euclidean_unit_ball_volume R n.+1.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n.+1).2.
pose Gamma := 8*(real_power omega (n.+1%:R)^-1)^-1.
have Gamma0 : 0 < Gamma by rewrite /Gamma mulr_gt0 ?ltr0n ?invr_gt0 //; exact: real_power_gt0.
exists Gamma; split=> // delta2 delta4 /[dup] d2_range /andP[d20 d21] /[dup] d4_range /andP[d40 d41].
have [s0 [kappa0 [lambda312 [s0_range [kappa00 [s0_kappa0 [kappa0_d4 [lambda_property apertures]]]]]]]] :=
  @menne_3_15_cone_constants R n.+1 delta2 delta4 (ltn0Sn n) d2_range d4_range.
have [/andP[lambda312_0 lambda312_1] _] := lambda_property.
pose lambda := lambda312/4.
have lambda0 : 0 < lambda by rewrite /lambda divr_gt0 ?ltr0n.
have lambda1 : lambda < 1 by rewrite /lambda ltr_pdivrMr ?ltr0n //; lra.
have lambda_half : 2*lambda <= lambda312 by rewrite /lambda; lra.
exists lambda; split; first by rewrite lambda0 lambda1.
move=> m Q gamma L M delta1 delta3 delta5 m0 Q0 gamma0 iso L0 M1
  /andP[d10 d11] /andP[d30 d31] /[dup] d5_range /andP[d50 d51] d5_small.
pose L' := Num.min L (Num.min (delta4/3) (Q%:R+1)^-1).
have L'0 : 0 < L' by rewrite /L' !lt_min L0 divr_gt0 ?ltr0n ?d40 // invr_gt0 addr_gt0 ?ltr0n ?ltr01.
have L'_L : L' <= L by rewrite /L' ge_min lexx.
have L'_height : L' <= (Q%:R+1)^-1 by rewrite /L' !ge_min lexx !orbT.
have [s [kappa [s_range [s_ge [kappa_pos [s_kappa [kappa_d4 [kappa_lambda [kappa_L kappa_L']]]]]]]]] :=
  apertures Q L' Q0 L'0.
have [s_pos s1] := andP s_range.
have [s0_pos s01] := andP s0_range.
have s_range' : 0 <= s < 1 by rewrite (ltW s_pos) s1.
have s0_range' : 0 <= s0 < 1 by rewrite (ltW s0_pos) s01.
have M0 : 0 <= M := le_trans ler01 M1.
pose delta' := Num.min delta5 (Num.min (delta2/3) (delta3/2)).
have d'_0 : 0 < delta' by rewrite /delta' !lt_min d50 !divr_gt0 ?ltr0n ?d20 ?d30.
have d'_5 : delta' <= delta5 by rewrite /delta' ge_min lexx.
have d'_2 : delta' <= delta2/3 by rewrite /delta' !ge_min lexx !orbT.
have d'_3 : delta' <= delta3/2 by rewrite /delta' !ge_min lexx !orbT.
have d'_1 : delta' < 1 by apply: le_lt_trans d'_2 _; rewrite ltr_pdivrMr ?ltr0n //; lra.
have half_d3 : 0 < delta3/2 by rewrite divr_gt0 ?ltr0n.
have half_d2 : 0 < delta2/2 by rewrite divr_gt0 ?ltr0n.
have third_d2 : 0 < delta2/3 by rewrite divr_gt0 ?ltr0n.
have d34 : 0 < 1-delta3/2 by lra.
have [e34 e34_0 property34] := @menne_3_4_open R (@menne_3_4 R) m n.+1 gamma (1-delta3/2)
  (ltn0Sn n) gamma0 iso d34.
have offset := @menne_3_11_open R theorem311 m n.+1.
have [e_single e_single0 property_single] := offset 1%N M (delta3/2) s m0 (ltn0Sn n) (ltn0Sn 0) M0 half_d3 s_range'.
have [e_large e_large0 property_large] := offset Q.+1 M (delta2/2) s m0 (ltn0Sn n) (ltn0Sn Q) M0 half_d2 s_range'.
have [e_defect e_defect0 property_defect] := offset Q M (1/4) s m0 (ltn0Sn n) Q0 M0
  (divr_gt0 ltr01 (ltr0n R 4)) s_range'.
have max_nonneg : 0 <= Num.max M 2 by rewrite le_max M0.
have [e32 e32_0 property32] := @menne_3_2_open R theorem32 m n.+1 delta' s (Num.max M 2)
  m0 (ltn0Sn n) (andb_true_intro (conj d'_0 d'_1)) s_range' max_nonneg.
have [e_close e_close0 property_close] := offset Q M (delta2/3) s m0 (ltn0Sn n) Q0 M0 third_d2 s_range'.
have [e_point e_point0 property_point] := @menne_3_12_open R theorem312 m n.+1 Q delta5 delta2 s s0 M lambda312
  m0 (ltn0Sn n) Q0 d5_range d2_range s_range' s0_range' M0 lambda_property.
have [e_mass e_mass0 property_mass] := @menne_3_12_open R theorem312 m n.+1 Q 1 delta2 0 s0 M lambda312
  m0 (ltn0Sn n) Q0 (andb_true_intro (conj ltr01 (lexx _))) d2_range
  (andb_true_intro (conj (lexx (0:R)) ltr01)) s0_range' M0 lambda_property.
pose minimum := Num.min e34 (Num.min e_single (Num.min e_large (Num.min e_defect
  (Num.min e32 (Num.min e_close (Num.min e_point e_mass)))))).
have minimum0 : 0 < minimum by rewrite /minimum !lt_min e34_0 e_single0 e_large0 e_defect0 e32_0 e_close0 e_point0 e_mass0.
have [epsilon [epsilon0 [epsilon_gamma [epsilon_le coarea]]]] :=
  @menne_3_15_epsilon_exists R n.+1 Q gamma delta1 (fun _ => minimum)
    (ltn0Sn n) Q0 gamma0 d10 (fun _ => minimum0).
have eps_min : epsilon <= minimum := epsilon_le ord0.
have eps34 : epsilon <= e34 by apply: le_trans eps_min _; rewrite /minimum ge_min lexx.
have eps_single : epsilon <= e_single by apply: le_trans eps_min _; rewrite /minimum !ge_min lexx !orbT.
have eps_large : epsilon <= e_large by apply: le_trans eps_min _; rewrite /minimum !ge_min lexx !orbT.
have eps_defect : epsilon <= e_defect by apply: le_trans eps_min _; rewrite /minimum !ge_min lexx !orbT.
have eps32 : epsilon <= e32 by apply: le_trans eps_min _; rewrite /minimum !ge_min lexx !orbT.
have eps_close : epsilon <= e_close by apply: le_trans eps_min _; rewrite /minimum !ge_min lexx !orbT.
have eps_point : epsilon <= e_point by apply: le_trans eps_min _; rewrite /minimum !ge_min lexx !orbT.
have eps_mass : epsilon <= e_mass by apply: le_trans eps_min _; rewrite /minimum !ge_min lexx !orbT.
have [coarea_lower coarea_defect coarea_half] := coarea epsilon (andb_true_intro (conj (ltW epsilon0) (lexx _))).
have coarea0 : 0 < 1-n.+1%:R*epsilon^+2 := lt_le_trans (divr_gt0 ltr01 (ltr0n R 2)) coarea_half.
exists epsilon; split=> // a r h T pi sigma V epsilon1 C U mu
  r0 h0 projections h_margin integral_V bounded_V lower_C upper_C slab mass_U /[dup] e1_range /andP[e10 e1_le].
pose variation := @allard_local_total_first_variation R (n.+1+m) n.+1 U V.
pose tilt := menne_local_tilt T V.
pose B := menne_3_15_bad_set mu variation tilt C r epsilon1.
pose A := C `\` B.
pose H := menne_3_15_H mu variation tilt C r epsilon delta5.
pose Leb := @euclidean_lebesgue_measure R n.+1.
pose Y := menne_3_15_Y mu pi A Q a r.
pose f := menne_3_15_f mu pi sigma A Q.
have eps1_gamma := le_trans e1_le epsilon_gamma.
have eps1_34 := le_trans e1_le eps34.
have eps1_single := le_trans e1_le eps_single.
have eps1_large := le_trans e1_le eps_large.
have eps1_defect := le_trans e1_le eps_defect.
have eps1_close := le_trans e1_le eps_close.
have eps1_point := le_trans e1_le eps_point.
have eps1_mass := le_trans e1_le eps_mass.
have [Lf [meas_Y [Y_base least_f Lf_L'] [borel_A borel_B height fibre] defect count]] :=
  @menne_3_15_1_2_3_fibre_estimates R n.+1 m Q a r h T pi sigma projections r0 V integral_V bounded_V
    epsilon1 epsilon gamma s kappa L' M delta1 delta2 delta3 delta4 e34 e_single e_large e_defect
    (ltn0Sn n) m0 Q0 d10 d2_range d30 M1 s_pos (ltW kappa_pos) s_kappa kappa_d4 kappa_L e1_range
    eps1_gamma eps1_34 eps1_single eps1_large eps1_defect coarea_half coarea_defect coarea_lower
    property34 property_single property_large property_defect (ltac:(by rewrite mulrA)) (ltac:(by rewrite mulrA))
    (ltac:(by rewrite mulrA)) (ltac:(by rewrite mulrA)).
have [Lf0 lip_f] := least_metric_lipschitz_bound least_f.
have lip_L' : is_metric_lipschitz_bound Y f L'.
  split; first exact: ltW L'0.
  move=> y z Yy Yz; apply: le_trans (lip_f y z Yy Yz) _.
  exact: (@ler_wpM2r R _ (mdist_ge0 y z) _ _ Lf_L').
have [near A_H graph [null_Y null_H]] := @menne_3_15_4_5_nearby_fibres R n.+1 m Q a r h T pi sigma
  projections r0 V integral_V bounded_V epsilon1 epsilon gamma s s0 kappa kappa0 L' M delta' delta2 delta3 delta4
  delta5 lambda312 e34 e_single e_close e_defect e32 e_point (ltn0Sn n) gamma0 iso d2_range d30 d5_range
  d5_small M1 L'0 coarea0 s_pos (ltW kappa_pos) s_kappa kappa_L' s0_pos (ltW kappa00) s0_kappa0 kappa0_d4
  kappa_d4 kappa_lambda lambda_property.1 d'_5 d'_2 d'_3 property34 property_single property_close property_defect
  property32 property_point e1_range eps1_34 eps1_gamma eps1_single eps1_close eps1_defect eps1_point eps32
  upper_C slab mass_U count lip_L'.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have borel_mu := fun S => @allard_local_weight_borel_measurable R (n.+1+m) n.+1 U V S integral_V.1.
have H_C : H `<=` C by move=> x [].
have C_U : C `<=` U by move=> x Cx; exists x=> //; rewrite /metric_open_ball /mkset mdistxx mulr_gt0 ?ltr0n.
have finite_U : (mu U < +oo)%E := le_lt_trans mass_U (ltry _).
have finite_H : (mu H < +oo)%E := le_lt_trans (measure_mono measure_mu (subset_trans H_C C_U)) finite_U.
have coarea_Y W : W `<=` Y -> (mu (A `&` (pi @^-1` W)) <= (2*Q%:R : R)%:E*Leb W)%E.
  move=> W_Y.
  have compare := @menne_3_15_full_fibre_coarea_bound R n.+1 m T pi sigma projections a r h V Q epsilon1 epsilon s
    (ltn0Sn n) Q0 r0 e1_range coarea0 integral_V bounded_V finite_U (ltW s_pos) count W W_Y.
  pose c : R := 1-n.+1%:R*epsilon^+2.
  have two0 : 0 <= (2:R) := ler0n R 2.
  have two_c : ((1:R)%:E <= (2*c)%:E)%E.
    have twice_half : 2*(1/2:R) = 1 by rewrite div1r mulfV ?pnatr_eq0.
    rewrite lee_fin -{1}twice_half.
    exact: (@ler_wpM2l R 2 two0 _ _ coarea_half).
  have mass_W0 := measure_nonnegative measure_mu (A `&` (pi @^-1` W)).
  have lower := @lee_wpmul2r R _ mass_W0 _ _ two_c.
  rewrite mul1e EFinM -muleA in lower.
  have twoE0 : (0 <= (2:R)%:E)%E by rewrite lee_fin.
  have upper_bound := @lee_wpmul2l R _ twoE0 _ _ compare.
  rewrite [in leRHS]muleA -EFinM in upper_bound.
  exact: le_trans lower upper_bound.
have fibre_mass y tau : Y y -> 0 < tau <= lambda312*r ->
    (mu (\bigcup_(x in menne_3_15_positive_fibre mu pi A y) metric_closed_ball x tau) <=
      ((Q%:R+1)*omega*tau^+n.+1)%:E)%E.
  move=> Yy tau_range.
  exact: (@menne_3_15_height_fibre_mass R n.+1 m T pi sigma projections a r h V epsilon1 Q
    M s0 kappa0 delta2 delta4 lambda312 e_mass y tau Q0 r0 M1 s0_pos (ltW kappa00) s0_kappa0 kappa0_d4
    eps1_mass integral_V bounded_V property_mass mass_U upper_C Yy tau_range (fun x hx => height x hx.1.1 hx.2)).
have A_U : A `<=` U by move=> x [Cx _]; exact: C_U x Cx.
have null_N := @menne_3_15_N_null R n.+1 m T pi sigma projections U V A Q s a r
  (@menne_ball_union_open R n.+1 m C (2*r)) integral_V A_U (ltW s_pos) count.
have coarea_H W : W `<=` Y -> (mu (H `&` (pi @^-1` W)) <= (2*Q%:R : R)%:E*Leb W)%E.
  move=> W_Y.
  have compare_W : H `&` (pi @^-1` W) `<=` A `&` (pi @^-1` W).
    move=> x [Hx projected].
    have Yx := W_Y _ projected.
    have in_graph : menne_qvalued_graph Y f (pi x,sigma x).
      by rewrite -graph; exists x.
    have [from_fibre _ _] := fibre (pi x) Yx.
    have [z [Az pz] sz] := from_fibre _ in_graph.2.
    have same := menne_fibre_injective projections pz sz.
    subst z; exact: (conj Az projected).
  exact: le_trans (measure_mono measure_mu compare_W) (coarea_Y W W_Y).
have radius_factor : 4*lambda = lambda312 by rewrite /lambda mulrC divfK ?pnatr_eq0.
exists Lf; split; first exact: null_N.
split; first exact: coarea_H.
split; first by rewrite radius_factor; exact: fibre_mass.
split=> //; split; first by split=> //; exact: le_trans Lf_L' L'_L.
split.
  by split=> // x Ax _ positive; exact: height x Ax positive.
split; first exact: defect.
split.
  split=> // x Hx; have [bound nearby] := near x Hx; split=> // y Yy near_y.
  have [z Az [nat_z slope]] := nearby y Yy near_y.
  exists z=> //; split=> //; exact: le_trans slope (ler_wpM2r (inner_norm_nonnegative _ _) L'_L).
split; first by split.
split.
  move=> q S d g small q1 distance.
  exact: (@menne_3_15_6_plane_height R n m Q T pi sigma projections mu A H a r lambda L' lambda312 h S d q
    measure_mu borel_mu finite_H Q0 r0 (andb_true_intro (conj lambda0 (ltW lambda1))) lambda_half
    (andb_true_intro (conj L'0 L'_height)) H_C meas_Y small q1 distance lip_L' graph
    (fun x Hx => (near x Hx).2) coarea_Y null_H fibre_mass).
have [Lf' [least_f' almost]] := @menne_3_15_7 R n m T pi sigma projections a r h V Q epsilon1 epsilon delta5
  Lf Q0 r0 integral_V meas_Y Lf0 lip_f graph.
have <- : Lf' = Lf := least_metric_lipschitz_unique least_f' least_f.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R n.+1) _
  ((measure_almost_everywhere_on_implication _ _ _).1 almost)).
move=> y at_y Yy.
have [v [D [slope [maximum conditions]]]] := at_y Yy.
have [model strong tangents [_ slope_E] [attained [_ bound]]] := conditions.
exists v, D; split=> //.
- by move=> x Hx px; have [S [dS [carrier _]]] := tangents x (conj Hx px); exists S.
- move=> x S Hx px dS; have [S' [dS' [_ gap_le]]] := tangents x (conj Hx px).
  have <- : S' = S := partial_function_single_valued dS' dS.
  by rewrite slope_E lee_fin.
- have [x [S [[Hx px] [dS maximum_E]]]] := attained.
  exists x; first by split.
  exists S=> //; rewrite slope_E lee_fin -expr2 -maximum_E.
  exact: bound.
Qed.

Theorem menne_3_15_of_canonical_fibres (R : realType) :
  menne_3_15_canonical_fibres R -> menne_3_15_statement R.
Proof.
move=> canonical n n0; have [Gamma6 [Gamma6_0 parameters]] := canonical n n0.
exists Gamma6; split=> // delta2 delta4 d2 d4.
have [lambda4 [lambda4_range thresholds]] := parameters delta2 delta4 d2 d4.
exists lambda4; split=> // m Q gamma L M delta1 delta3 delta5 m0 Q0 gamma0 iso L0 M1 d1 d3 d5 d5_small.
have [epsilon [epsilon0 local]] := thresholds m Q gamma L M delta1 delta3 delta5 m0 Q0 gamma0 iso L0 M1 d1 d3 d5 d5_small.
exists epsilon; split=> // a r h T pi sigma V epsilon1 C U mu r0 h0 projections h_margin integral_V bounded_V
  mass_lower mass_upper boundary mass_U small.
have [Lf [_ [_ [_ results]]]] := local a r h T pi sigma V epsilon1 r0 h0 projections h_margin integral_V bounded_V
  mass_lower mass_upper boundary mass_U small.
pose variation := @allard_local_total_first_variation R (n+m) n U V.
pose A := C `\` menne_3_15_bad_set mu variation (menne_local_tilt T V) C r epsilon1.
exists (menne_3_15_Y mu pi A Q a r), (menne_3_15_f mu pi sigma A Q), Lf.
exact: results.
Qed.

Theorem menne_3_15_with_canonical_fibres (R : realType) : menne_3_15_canonical_fibres R.
Proof.
apply: (@menne_3_15_canonical_fibres_of_multilayer_bounds R).
- exact: (@ConeLowerBound.menne_3_2 R).
- exact: (@MultilayerVariableOffset.menne_3_11 R).
- exact: (@MultilayerHeightEstimate.menne_3_12 R).
Qed.

Theorem menne_3_15 (R : realType) : menne_3_15_statement R.
Proof. exact: (@menne_3_15_of_canonical_fibres R (menne_3_15_with_canonical_fibres R)). Qed.
