(** Menne (2012), Lemma 5.7(8), pp. 29 and 32–35. The radius in
    the fibre estimates depends only on m and the two cylinder margins.
    As in the choice of constants on p. 30, the proof uses a smaller
    internal Lipschitz bound and density margin. The height inequality
    applies to the weight restricted to H defined by the given margin. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricDensities MeasureSupport MeasureBasic MeasureUP EuclideanBallVolume EuclideanLebesgueDimensions
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MetricSubsetBackground ExtendedPositivePower CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardLocalWeightRegularity.
From Menne2010 Require Import ApproximationStatement MultilayerStatements DensityLowerBoundStatement
  Menne2009IsoperimetricStatement Menne2009Remark24 MatchingMetric.
From Menne2012 Require Import Approximation315 Approximation315Function Lemma57Statement Lemma314HeightTransfer
  Lemma57HeightStatement Lemma57HeightEstimate Lemma57HeightCoverNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MenneHeight.
Variable R : realType.
Local Notation E m k := (R_n R (m+k)).
Local Notation X m k := (inner_metric_space (@euclidean_inner_productP R (m+k))).
Local Notation Xm m := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G m k := (projection_grassmann R (m+k) m).
Local Notation Loc m k W := (@metric_subset R (grassmann_bundle R (m+k) m)
  (@grassmann_bundle_point R (m+k) m @^-1` W)).
Local Notation omega m := (euclidean_unit_ball_volume R m).

Theorem menne2012_5_7_8 (m : nat) (delta2 delta4 : R) :
  (0 < m)%N -> 0 < delta2 <= 1 -> 0 < delta4 <= 1 ->
  exists epsilon8 : R, 0 < epsilon8 /\
  forall (k Q : nat) (L M delta1 delta3 delta5 : R),
    (0 < k)%N -> (0 < Q)%N -> 0 < L -> 1 <= M ->
    0 < delta1 <= 1 -> 0 < delta3 <= 1 -> 0 < delta5 <= 1 ->
  exists epsilon : R, 0 < epsilon /\
  forall (r : R) (h : \bar R) (T : G m k) (p : Hom (E m k) (R_n R m)) (q : Hom (E m k) (R_n R k))
    (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2*r))) -> \bar R)
    (delta tolerance : R) (f : R_n R m -> menne_multiple_point_space (Xm k) Q),
    let C := menne_cylinder T 0 r h in
    let U := menne_ball_union C (2*r) in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (m+k) m U V in
    let tilt := menne_local_tilt T V in
    let A := C `\` menne_3_15_bad_set mu variation tilt C r delta in
    let H := menne_3_15_H mu variation tilt C r tolerance delta5 in
    let X1 := menne2012_X1 mu p A r Q in
    0 < tolerance <= epsilon ->
    menne2012_5_7_hypotheses (m+k) Q M delta1 delta2 delta3 delta4 epsilon p q V delta ->
    menne2012_f_requirement mu p q A r f ->
    exists (j : Hom (R_n R m) (E m k)) (jperp : Hom (R_n R k) (E m k)),
      (forall y, p (j y) = y) /\ (forall z, q (jperp z) = z) /\
      (forall x : X m k, j (p x)+jperp (q x) = x) /\
      @menne2012_5_7_8_height_conclusion R m k Q T p q j X1 f mu H r L h jperp epsilon8
        (@menne2012_5_7_8_height_constant R m).
Proof.
move=> m0 d2 d4.
have [Gamma6 [_ at_margins]] := (@menne_3_15_with_canonical_fibres R) m m0.
have [lambda4 [/andP[lambda4_0 _] at_parameters]] := at_margins delta2 delta4 d2 d4.
pose lambda312 := 4*lambda4.
have lambda312_0 : 0 < lambda312 by rewrite /lambda312 mulr_gt0 ?ltr0n.
pose lambda := Num.min 1 (Num.min lambda4 (lambda312/2)).
have lambda0 : 0 < lambda by rewrite /lambda !lt_min ltr01 lambda4_0 divr_gt0 ?lambda312_0 ?ltr0n.
pose epsilon8 := (1/2)*(lambda/6)^+m.
have epsilon8_0 : 0 < epsilon8 by rewrite /epsilon8 mulr_gt0 ?exprn_gt0 ?divr_gt0 ?ltr0n ?lambda0.
exists epsilon8; split=> // k Q L M delta1 delta3 delta5 k0 Q0 L0 M1 d1 d3 /[dup] d5 /andP[d50 d51].
pose gamma := menne_3_3_gamma R m.
have [gamma0 iso _ _] := @menne_3_3_gamma_properties R m m0.
pose threshold := ((2 * gamma * m%:R)^-1)^+m / omega m.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
have threshold0 : 0 < threshold.
  by rewrite /threshold divr_gt0 ?exprn_gt0 ?invr_gt0 ?mulr_gt0 ?ltr0n ?gamma0 ?m0 ?omega0.
pose delta' := Num.min delta5 threshold.
have d'_0 : 0 < delta' by rewrite /delta' lt_min d50 threshold0.
have d'_5 : delta' <= delta5 by rewrite /delta' ge_min lexx.
have d'_threshold : delta' <= threshold by rewrite /delta' ge_min lexx orbT.
have d'_range : 0 < delta' <= 1 by rewrite d'_0 (le_trans d'_5 d51).
pose L' := Num.min L 1.
have L'_0 : 0 < L' by rewrite /L' lt_min L0 ltr01.
have L'_range : 0 <= L' <= 1 by rewrite (ltW L'_0) /L' ge_min lexx orbT.
have L'_L : L' <= L by rewrite /L' ge_min lexx.
have [epsilon [epsilon0 local]] := at_parameters k Q gamma L' M delta1 delta3 delta'
  k0 Q0 gamma0 (iso k) L'_0 M1 d1 d3 d'_range d'_threshold.
exists epsilon; split=> // r h T p q V delta tolerance f C U mu variation tilt A H X1 /andP[_ tolerance_le].
move=> [[_ _ _ r0 h0] [margin projections] [integral_V bounded_V] [mass_lower mass_upper boundary mass_U] small]
  requirement.
have [Lf [_ [coarea [fibre_mass results]]]] := local 0 r h T p q V delta r0 h0 projections margin
  integral_V bounded_V mass_lower mass_upper boundary mass_U small.
have [meas_Y [lip_info [_ [_ [near_info [[null_Y null_H] _]]]]]] := results.
have [_ least_f Lf_L'] := lip_info.
have [near_support A_H graph] := near_info.
pose H' := menne_3_15_H mu variation tilt C r epsilon delta'.
pose Y := menne_3_15_Y mu p A Q 0 r.
pose f315 := menne_3_15_f mu p q A Q.
have Y_E := @menne_3_15_Y_X1 R m k mu p A Q r.
have [_ lip315] := least_metric_lipschitz_bound least_f.
have agrees y (Xy : X1 y) : f315 y = f y :=
  @menne2012_f_requirement_unique R m k Q T p q projections mu A r f requirement y Xy.
have lip_f : is_metric_lipschitz_bound X1 f L'.
  split; first exact: ltW L'_0.
  move=> x y Xx Xy; rewrite -(agrees x Xx) -(agrees y Xy).
  have Yx : Y x by rewrite /Y Y_E.
  have Yy : Y y by rewrite /Y Y_E.
  exact: le_trans (lip315 x y Yx Yy) (ler_wpM2r (mdist_ge0 x y) Lf_L').
have height_near x (Hx : H' x) :
    ((inner_norm (@euclidean_inner_productP R k) (q x))%:E <= h-(delta4*r)%:E)%E.
  by move: (near_support x Hx).1; rewrite subr0.
have [height' near' A_H' graph' _] :=
  @menne2012_3_14_5_6_of_3_15 R m k Q T p q projections mu A H' r lambda4 L' delta4 h f
    requirement height_near (fun x Hx => (near_support x Hx).2) A_H graph null_Y null_H.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have borel_mu := fun S => @allard_local_weight_borel_measurable R (m+k) m U V S integral_V.1.
have C_U : C `<=` U by move=> x Cx; exists x=> //; rewrite /metric_open_ball /mkset mdistxx mulr_gt0 ?ltr0n.
have finite_H' : (mu H' < +oo)%E.
  apply: le_lt_trans (measure_mono measure_mu (fun x (hx : H' x) => C_U x hx.1)) _.
  exact: le_lt_trans mass_U (ltry _).
have height_H' x : H' x -> ((inner_norm (@euclidean_inner_productP R k) (q x))%:E <= h)%E.
  move=> Hx; apply: le_trans (height' x Hx) _.
  have margin0 : (0 <= (delta4*r)%:E)%E by rewrite lee_fin; exact: mulr_ge0 (ltW (andP d4).1) (ltW r0).
  by rewrite -{2}(adde0 h); apply: leeD (lexx h) _; rewrite leeNl oppe0.
have H_H' : H `<=` H'.
  move=> x [Cx [varok [tiltok mass]]]; split=> //.
  have tolerance_E : (tolerance%:E <= epsilon%:E)%E by rewrite lee_fin.
  split.
  - exact: le_trans varok (lee_wpmul2r (extended_positive_power_nonnegative _ _) tolerance_E).
  split.
  - exact: le_trans tiltok (lee_wpmul2r (measure_nonnegative measure_mu _) tolerance_E).
  move=> tau tr.
  apply: le_trans _ (mass tau tr); rewrite lee_fin -!mulrA.
  exact: (@ler_wpM2r R _ (mulr_ge0 (ltW omega0) (exprn_ge0 _ (ltW (andP tr).1))) _ _ d'_5).
rewrite ?Y_E in meas_Y coarea fibre_mass null_H.
have [j [jperp [pj [qj [inverse [_ bound]]]]]] :=
  @menne2012_5_7_8_of_fibre_estimates_on_subset R m k Q T p q mu A H' r L' lambda4 lambda312 h f H
    H_H' projections measure_mu borel_mu finite_H' m0 Q0 r0 L'_range lambda4_0 lambda312_0
    meas_Y lip_f height_H' A_H' graph' (fun x y Hx => near' x Hx y) coarea null_H fibre_mass.
exists j, jperp; split=> //; split=> //; split=> //.
move=> c rho P base F C0 E_psi defect cr rho0 rho_r deficit nonempty P_C transport d g distance comparison.
have [d_lip g_lip height_bound] := bound c rho P cr rho0 rho_r deficit nonempty P_C transport d g distance comparison.
split; [exact: d_lip | | exact: height_bound].
split.
- exact: (mulr_ge0 (sqrtr_ge0 _) (addr_ge0 ler01 (ltW L0))).
- move=> x y Fx Fy; apply: le_trans (g_lip.2 x y Fx Fy) _.
  apply: (@ler_wpM2r R _ (mdist_ge0 x y)).
  exact: (@ler_wpM2l R _ (sqrtr_ge0 _) _ _ (lerD (lexx (1:R)) L'_L)).
Qed.

End MenneHeight.
