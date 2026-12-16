(** Menne (2010), proof of Lemma 3.15(1)–(3), pp. 391–394.
    The height and multiplicity estimates give the full-fibre set,
    its Lipschitz multiple-valued function, and the defect bound.
    The fibre notation is also used in Menne (2012), Lemma 3.14. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricSubsetBackground CoveringFamilyUP MetricClosedBalls MetricDensities PartialFunctionUP MeasureSupport
  MeasureUP MeasureBasic TopologicalBorel BorelFamilyBasic LipschitzUP NonnegativeSum
  EuclideanLebesgueDimensions EuclideanBallVolume.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalIntegralDensity.
From Menne2010 Require Import MultiplePoints MatchingMetric MultiplePointMass HallMatching
  ApproximationStatement MultilayerStatements Menne2009Statements DensityLowerBoundStatement
  RadialDensityPrerequisite.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry Approximation315Borel
  Approximation315Balls Approximation315Height Approximation315Function Approximation315Null Approximation315Defect
  Approximation315Graph Approximation315ClosureNull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationFibreEstimates.
Variables (R : realType) (n m Q : nat).
Local Notation E := (R_n R (n+m)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+m))).
Local Notation Y0 := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm (@euclidean_inner_productP R (n+m))).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R (n+m) n).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variables (a : X) (r : R) (h : \bar R) (T : G) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypotheses (projections : menne_3_14_projections T pi sigma) (r0 : 0 < r).
Local Notation P := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2*r)).
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Hypotheses (integral_V : is_local_integral_varifold V) (bounded_V : menne_locally_bounded_variation V).
Variables (epsilon1 epsilon : R).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n+m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).
Local Notation upper := (upper_metric_density n mu).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).
Local Notation base := (metric_closed_ball (pi a : Y0) r).
Local Notation C3 := (base `\` (Y `\` (pi @` B))).
Local Notation D3 := (C `&` (pi @^-1` C3)).
Local Notation v := (omega*r^+n).
Local Notation q := (Q%:R : R).
Local Notation c := (1-n%:R*epsilon ^+ 2).

Theorem menne_3_15_1_2_3_fibre_estimates
    (gamma s kappa L M delta1 delta2 delta3 delta4 epsilon34 eps_single eps_large eps_defect : R) :
  (0 < n)%N -> (0 < m)%N -> (0 < Q)%N -> 0 < delta1 -> 0 < delta2 <= 1 -> 0 < delta3 -> 1 <= M ->
  0 < s -> 0 <= kappa -> s^+2*(1+kappa^+2) = 1 -> 2*kappa <= delta4 -> Num.sqrt q*kappa <= L ->
  0 < epsilon1 <= epsilon -> epsilon1 <= (2*gamma)^-1 -> epsilon1 <= epsilon34 ->
  epsilon1 <= eps_single -> epsilon1 <= eps_large -> epsilon1 <= eps_defect ->
  1/2 <= c -> q-1/2 <= c*(q-1/4) -> q-1+delta1/2 <= c*(q-1+delta1) ->
  menne_3_4_open_property m n gamma (1-delta3/2) epsilon34 ->
  menne_3_11_open_property m n 1 M (delta3/2) s eps_single ->
  menne_3_11_open_property m n Q.+1 M (delta2/2) s eps_large ->
  menne_3_11_open_property m n Q M (1/4) s eps_defect ->
  (((q-1+delta1)*v)%:E <= mu C)%E -> (mu C <= ((q+1-delta2)*v)%:E)%E ->
  (mu (menne_cylinder T a r (h+(delta4*r)%:E)%E `\`
       menne_cylinder T a r (h-(2*delta4*r)%:E)%E) <= ((1-delta3)*v)%:E)%E ->
  (mu U <= (M*v)%:E)%E ->
  exists Lf : R,
    [ /\ measure_measurable Leb Y,
      [/\ Y `<=` base, is_least_metric_lipschitz_constant Y f Lf & Lf <= L],
      [/\ borel_set A, borel_set B,
        (forall x, A x -> (0 < upper x)%E -> (Nm (sigma x-sigma a))%:E <= h-(delta4*r)%:E)%E &
        forall y, Y y ->
          [/\ forall z, menne_qpoint_support (f y) z -> exists2 x, A x /\ pi x = y & sigma x = z,
            forall x, A x -> pi x = y -> exists t, partial_function_graph (metric_density n mu) x t &
            forall S : set Z, menne_multiple_point_mass R (f y) S =
              nonnegative_sum [set x | A x /\ pi x = y /\ S (sigma x)] upper]],
      (Leb C3 + mu D3 <= (menne_3_15_gamma3 n Q delta1)%:E * mu B)%E &
      forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
        (forall x y, Xs x -> Xs y -> N (P (y-x)) <= s*N (y-x)) ->
        (nonnegative_sum Xs upper <= q%:E)%E ].
Proof.
move=> n0 m0 Q0 d10 d2range d30 M1 s0 kappa0 s_kappa kappa_d4 kappa_L eps_range eps_gamma eps_34
  eps_single_le eps_large_le eps_defect_le coarea_half coarea_defect coarea_lower property34 property_single
  property_large property_defect lower_C upper_C slab mass_U.
have eps0 := (andP eps_range).1.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have open_U := @menne_ball_union_open R n m C (2*r).
have finite_U : (mu U < +oo)%E := le_lt_trans mass_U (ltry _).
have mass_U' : (mu U <= (M*omega*r^+n)%:E)%E by rewrite -mulrA.
have upper_C' : (mu C <= ((q+1-delta2)*omega*r^+n)%:E)%E by rewrite -mulrA.
have slab' : (mu (menne_cylinder T a r (h+(delta4*r)%:E)%E `\`
    menne_cylinder T a r (h-(2*delta4*r)%:E)%E) <= ((1-delta3)*omega*r^+n)%:E)%E.
  by rewrite -[in leRHS]mulrA.
have borel_B := @menne_3_15_bad_set_borel R n m T pi sigma a r h projections r0
  V epsilon1 integral_V bounded_V finite_U n0 eps0.
have borel_A := borel_set_difference (@menne_cylinder_borel R n m T pi sigma a r h projections) borel_B.
have [meas_Y _] := @menne_3_15_YZ_measurable R n m T pi sigma projections U V A Q a r
  Q0 open_U integral_V finite_U borel_A.
have height x : A x -> (0 < upper x)%E -> ((Nm (sigma x-sigma a))%:E <= h-(delta4*r)%:E)%E.
  move=> Ax positive.
  have support_x := menne_upper_density_support measure_mu positive.
  exact: (menne_3_15_height projections r0 integral_V bounded_V d30 M1 s0 kappa0 s_kappa kappa_d4
    property34 property_single eps0 eps_34 eps_gamma eps_single_le slab' mass_U' Ax support_x positive).
have count Xs : Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x y, Xs x -> Xs y -> N (P (y-x)) <= s*N (y-x)) ->
    (nonnegative_sum Xs upper <= q%:E)%E.
  move=> Xs_A natural flat.
  exact: (menne_3_15_counting projections r0 integral_V bounded_V d2range d30 M1 s0 kappa0 s_kappa kappa_d4
    property34 property_single property_large eps0 eps_34 eps_gamma eps_single_le eps_large_le
    upper_C' slab' mass_U' Xs_A natural flat).
have [Lf lip] := @menne_3_15_1 R n m mu pi sigma A Q T projections s kappa L a r
  s0 kappa0 s_kappa kappa_L (@menne_2_14 R) m0 Q0 count.
have v0 : 0 <= v := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R n).2) (exprn_ge0 n (ltW r0)).
have upper' : (mu C <= ((q+1)*v)%:E)%E.
  have smaller : q+1-delta2 <= q+1 by rewrite lerBlDr lerDl (ltW (andP d2range).1).
  apply: le_trans upper_C _; rewrite lee_fin.
  exact: (@ler_wpM2r R v v0 _ _ smaller).
have lower' : (((q-1+delta1/2)*v)%:E <= c%:E*mu C)%E.
  have c0 : 0 <= c := le_trans (ltW (divr_gt0 ltr01 (ltr0n R 2))) coarea_half.
  have cE0 : (0 <= c%:E)%E by rewrite lee_fin.
  have multiplied := @lee_wpmul2l R c%:E cE0 _ _ lower_C.
  apply: le_trans _ multiplied.
  rewrite -EFinM lee_fin [c*((q-1+delta1)*v)]mulrA.
  exact: (@ler_wpM2r R v v0 _ _ coarea_lower).
have defect := @menne_3_15_3_of_fibre_bounds R n m T pi sigma projections a r h V Q epsilon1 epsilon
  M s kappa delta4 delta1 eps_defect n0 Q0 r0 d10 eps_range coarea_half coarea_defect M1 s0 kappa0
  s_kappa kappa_d4 eps_defect_le integral_V bounded_V property_defect mass_U' lower' upper' count height.
exists Lf; split=> //; split=> // y Yy.
exact: (@menne_3_15_2_fibres R n m mu pi sigma A Q T projections a r y Yy).
Qed.

(** Menne (2010), proof of 3.15(4) and (5), pp. 394–396. The
    nearby point and the graph equality use the same local constants.
    The closure argument then uses the Lipschitz bound on those fibres. *)
Theorem menne_3_15_4_5_nearby_fibres
    (gamma s s0 kappa kappa0 L M delta' delta2 delta3 delta4 delta5 lambda312
      epsilon34 eps_single eps_close eps_defect epsilon32 epsilon312 : R) :
  let H := menne_3_15_H mu variation tilt C r epsilon delta5 in
  let lambda := lambda312/4 in
  (0 < n)%N -> 0 < gamma -> menne_3_3_isoperimetric_property n m gamma ->
  0 < delta2 <= 1 -> 0 < delta3 -> 0 < delta5 <= 1 ->
  delta5 <= ((2*gamma*n%:R)^-1)^+n/omega -> 1 <= M -> 0 < L -> 0 < c ->
  0 < s -> 0 <= kappa -> s^+2*(1+kappa^+2) = 1 -> kappa <= L ->
  0 < s0 -> 0 <= kappa0 -> s0^+2*(1+kappa0^+2) = 1 -> 2*kappa0 <= delta4 ->
  2*kappa <= delta4 -> 4*kappa <= lambda -> 0 < lambda312 < 1 ->
  delta' <= delta5 -> delta' <= delta2/3 -> delta' <= delta3/2 ->
  menne_3_4_open_property m n gamma (1-delta3/2) epsilon34 ->
  menne_3_11_open_property m n 1 M (delta3/2) s eps_single ->
  menne_3_11_open_property m n Q M (delta2/3) s eps_close ->
  menne_3_11_open_property m n Q M (1/4) s eps_defect ->
  menne_3_2_open_property m n delta' s (Num.max M 2) epsilon32 ->
  menne_3_12_open_property m n Q delta5 delta2 s s0 M lambda312 epsilon312 ->
  0 < epsilon1 <= epsilon -> epsilon1 <= epsilon34 -> epsilon1 <= (2*gamma)^-1 ->
  epsilon1 <= eps_single -> epsilon1 <= eps_close -> epsilon1 <= eps_defect -> epsilon1 <= epsilon312 ->
  epsilon <= epsilon32 -> (mu C <= ((q+1-delta2)*omega*r^+n)%:E)%E ->
  (mu (menne_cylinder T a r (h+(delta4*r)%:E)%E `\`
       menne_cylinder T a r (h-(2*delta4*r)%:E)%E) <= ((1-delta3)*omega*r^+n)%:E)%E ->
  (mu U <= (M*omega*r^+n)%:E)%E ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x y, Xs x -> Xs y -> N (P (y-x)) <= s*N (y-x)) -> (nonnegative_sum Xs upper <= q%:E)%E) ->
  is_metric_lipschitz_bound Y f L ->
  [ /\ (forall x, H x -> ((Nm (sigma (x-a)))%:E <= h-(delta4*r)%:E)%E /\
        forall y, Y y -> metric_closed_ball (pi x : Y0) (lambda*r) y ->
          exists2 z, A z /\ pi z = y &
            (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n mu) z (k%:R)%:E) /\
            N ((z-x)-P (z-x)) <= L*N (P (z-x))),
    (forall x, A x -> measure_support mu x -> (0 < upper x)%E -> H x),
    [set (pi x, sigma x) | x in H `&` (pi @^-1` Y)] = menne_qvalued_graph Y f &
    Leb (closure Y `\` Y) = 0%E /\ mu (H `&` (pi @^-1` (closure Y `\` Y))) = 0%E ].
Proof.
move=> H lambda n0 gamma0 iso d2_range d30 d5_range d5_small M1 L0 c0 s_pos kappa_nonneg s_kappa kappa_L
  s0_pos kappa0_nonneg s0_kappa0 kappa0_d4 kappa_d4 kappa_lambda /andP[lambda312_0 lambda312_1]
  d'_5 d'_2 d'_3 property34 property_single property_close property_defect property32 property312
  /[dup] eps_range /andP[eps0 eps_le] eps_34 eps_gamma eps_single_le eps_close_le eps_defect_le eps312_le
  eps32_le upper_C slab mass_U counting lip.
have lambda0 : 0 < lambda by rewrite /lambda divr_gt0 ?ltr0n.
have eps_nonneg := le_trans (ltW eps0) eps_le.
have near x (Hx : H x) := @menne_3_15_4_first R n m T pi sigma a r h projections r0 V epsilon1
  integral_V bounded_V Q gamma s s0 kappa kappa0 L M delta' delta2 delta3 delta4 delta5 lambda312
  epsilon epsilon34 eps_single eps_close epsilon32 epsilon312 x d2_range d30 d5_range M1 s_pos kappa_nonneg
  s_kappa kappa_L s0_pos kappa0_nonneg s0_kappa0 kappa0_d4 kappa_d4 kappa_lambda lambda312_1 d'_5 d'_2 d'_3
  property34 property_single property_close property32 property312 eps0 eps_34 eps_gamma eps_single_le
  eps_close_le eps312_le eps_nonneg eps32_le upper_C slab mass_U Hx.
have A_H x : A x -> measure_support mu x -> (0 < upper x)%E -> H x.
  move=> [Cx not_B] support_x positive.
  exact: (menne_3_15_A_in_H integral_V bounded_V (@menne2009_2_5_radial R) n0 r0 gamma0 iso
    eps0 eps_le eps_gamma d5_small Cx not_B positive support_x).
have graph := @menne_3_15_4_graph R n m T pi sigma a r h projections r0 V epsilon1 integral_V bounded_V
  Q gamma epsilon delta5 L lambda (@menne2009_2_5_radial R) n0 gamma0 iso eps0 eps_le eps_gamma
  d5_small (ltW lambda0) (fun x Hx => (near x Hx).2).
have nulls := @menne_3_15_5_of_fibre_bounds R n m T pi sigma projections a r h V
  Q epsilon1 epsilon delta5 M s L (lambda*r) eps_defect n0 r0 eps_range c0 M1 (ltW s_pos) (ltW L0)
  (mulr_gt0 lambda0 r0) eps_defect_le integral_V bounded_V mass_U property_defect counting lip.2
  (fun x Hx => (near x Hx).2).
by split.
Qed.

End ApproximationFibreEstimates.
