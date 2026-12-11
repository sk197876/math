(** Giusti (2003), section 10.2, equations (10.28)–(10.31).
    A homogeneous weak comparison in the interior solves
    the distributional equation in Federer 5.2.6. Use the
    actual weak gradient to evaluate the scalar derivatives
    in the system of coordinate tests. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  FieldCoordinateFunctional FieldCoordinateExpansion EuclideanInnerProduct
  EuclideanRankOneInner EuclideanHomInnerCharts HomInnerCoordinates
  EuclideanCoordinateMetric EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormClassOneUP
  NormRegularity NormRegularityLinearMaps NormRegularityOperations
  NormRegularityBilinear NormRegularityFiniteSum CoveringFamilyUP
  MetricClosedBalls SymmetricForms CurrentMapDifferential SmoothCompactSet
  SmoothFunctionSupport SmoothTestSpaces SmoothTestEvaluation Distributions
  MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral
  RealSubsetIntegralGraph RealSubsetIntegralAgreement SummableRealFunctionUP
  SummableRealArithmetic EllipticSystemForms ConstantEllipticHarmonic
  EllipticCoordinateEnergy EllipticFiniteTestIntegrals EllipticScalarGradient
  EllipticScalarTestValues EllipticDistributionSystem
  EllipticDistributionLimitUP EllipticScalarDensityLimit
  EllipticScalarDistributionUnique EllipticDensityDifferentialAction
  EllipticGradientTestBound EllipticInwardBalls EllipticDistributionRegularity
  EllipticContinuousDensityDistribution EuclideanBallVolume
  InnerNormedTopology BorelRegularMeasureUP CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureFiniteCharacteristicIntegral
  LatticeL1ApproximationLaws EuclideanStiefelInnerSplitting.
From Federer Require Import HomCompositionDeterminant ClassOneWeakHarmonic DistributionDirectionalDerivative SymmetricMonomialTuples
  DistributionIteratedDerivative RestrictedIntegralIdentity MeasureRestriction.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevFirstOrderTest SobolevCompactTestLp.
From Federer Require Import MeasurableFunctionUP PartialFunctionBasic
  MeasureIntegralGraphEquivalence RadialHolderExtensionPolar TotalScalarLpFiniteSeminorm InnerProductUP.
From Giusti2003 Require Import DirichletGradientAssembly DirichletEuclideanMeasurability
  BoundaryVolumeLoad BoundaryRestrictedSquareMajorant BoundaryTangentialGradientMoment.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section InteriorWeakDistributionalEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation B i j := (euclidean_rank_one_hom (e i) (v j)).
Variables (b : T) (rho : R).
Local Notation U := (metric_open_ball b rho).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation DP i := (@distribution_test_directional_derivative R X R^o
  NX NS GX GS U hU E ev hE D hD (e i)).
Local Notation Der i := (@distribution_directional_derivative R X R^o
  NX NS GX GS U hU E ev hE D hD (e i)).
Local Notation Dm := (@current_map_differential R m k U).
Variables (A : S_m H R^o 2) (g : X -> Y) (F : X -> H) (Dist : 'I_k -> DD).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).

Lemma giusti_10_28_weak_coordinate_distribution i j :
  @is_elliptic_scalar_distribution_density R m U hU (Dist j) (fun x => g x j) ->
  has_weak_derivative hU (gt_one_coordinate_multiindex i) (fun x => g x j) (fun x => F x (e i) j) ->
  @is_elliptic_scalar_distribution_density R m U hU (Der i (Dist j)) (fun x => F x (e i) j).
Proof.
move=> hDens [_ _ hWeak] p.
have [a [ha hb]] := hWeak p.
rewrite gt_7_22_coordinate_word /= hom_of_linearE in ha.
have hP := hDens (DP i p).
have eA := EFin_inj (measure_integral_unique ha hP).
rewrite distribution_directional_derivative_evaluation -eA.
by rewrite expr1 mulN1r in hb.
Qed.

Theorem giusti_10_28_interior_distributional_equation :
  (forall j, @is_elliptic_scalar_distribution_density R m U hU (Dist j)
    (fun x => g x j)) ->
  (forall i j, has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => g x j) (fun x => F x (e i) j)) ->
  (forall th, is_elliptic_system_test U th ->
    is_measure_subset_integral mu U
      (real_total_integrand (fun x => elliptic_form_value A (F x) (Dm th x))) 0%E) ->
  @is_elliptic_distributional_equation R m k U hU A Dist.
Proof.
move=> hDens hGrad hWeak th.
have [hTest hDer] := @elliptic_scalar_tests_vector_test R m k b rho th.
set Th := fun x => _ in hTest hDer.
have hW := hWeak Th hTest.
pose coeff i j l q := elliptic_form_value A (B i j) (B l q).
pose summand i j l q x :=
  coeff i j l q * (F x (e l) q * tv (DP i (th j)) x).
pose a i j l q := coeff i j l q * dv (Der l (Dist q)) (DP i (th j)).
have hTerm i j l q : is_measure_subset_integral mu U
    (real_total_integrand (summand i j l q)) (a i j l q)%:E.
  exact: (elliptic_test_subset_integral_scale hm _ (giusti_10_28_weak_coordinate_distribution
    (hDens q) (hGrad l q) (DP i (th j)))).
have hSum : is_measure_subset_integral mu U
    (real_total_integrand (fun x => \sum_(i < m) \sum_(j < k)
      \sum_(l < m) \sum_(q < k) summand i j l q x))
    (\sum_(i < m) \sum_(j < k) \sum_(l < m) \sum_(q < k) a i j l q)%:E.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> l.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> q.
  exact: hTerm.
have hEnergy : is_measure_subset_integral mu U
    (real_total_integrand (fun x => elliptic_form_value A (F x) (Dm Th x)))
    (\sum_(i < m) \sum_(j < k) \sum_(l < m) \sum_(q < k) a i j l q)%:E.
  apply: (@real_subset_integral_agreement R X mu U _ _ _ _ hSum)=> x hx.
  rewrite (elliptic_form_symmetric_bilinear A).2.
  rewrite elliptic_coordinate_energy pair_bigA.
  apply: eq_bigr=> -[i j] _.
  rewrite pair_bigA.
  apply: eq_bigr=> -[l q] _.
  rewrite /summand /coeff -(hDer x i j hx).
  set u := Dm Th x (e i) j.
  set w := F x (e l) q.
  set c := elliptic_form_value A (B i j) (B l q).
  by rewrite (mulrC (u * w) c) (mulrC u w).
have hEq := measure_integral_unique hW hEnergy.
by apply/esym/EFin_inj.
Qed.


Local Notation lam := (measure_restrict mu U).
Local Notation hlam := (measure_restrict_is_measure hm U).
Local Notation HT := (inner_metric_space hH).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation M f := (is_measure_measurable_function lam (partial_function_total (f : T -> HT))).
Local Notation I g a := (is_measure_integral lam (real_total_integrand g) a%:E).

Theorem giusti_10_28_interior_distributional_gradient_bound a :
  (forall j, @is_elliptic_scalar_distribution_density R m U hU (Dist j) (fun x => g x j)) ->
  (forall i j, has_weak_derivative hU (gt_one_coordinate_multiindex i)
    (fun x => g x j) (fun x => F x (e i) j)) ->
  M F -> I (fun x => (NH (F x))^+2) a ->
  @has_elliptic_distributional_gradient_bound R m k U hU Dist (Num.sqrt a).
Proof.
move=> hDens hG hF hA.
split; first exact: sqrtr_ge0.
move=> w.
pose P x := build (fun i j => tv (w i j) x).
have hTest i j := @gt_7_24_smooth_test_lp R m U hU (w i j) 2 (ler1n R 2).
have hP : M P.
  apply: (@giusti_10_61_euclidean_gradient_measurable R T m k lam hlam _)=> -[i j].
  have e0 : (fun x : T => P x (e i) j) = fun x : T => tv (w i j) x.
    by apply: funext=> x; rewrite /P giusti_10_61_assembled_gradientE.
  by rewrite e0; exact: (hTest i j).2.1.
have hSq i j : exists c : R, I (fun x => (tv (w i j) x)^+2) c /\ 0 <= c.
  pose c := (@finite_total_scalar_lp_norm R T lam (2:R)%:E (tv (w i j)))^+2.
  have [hI _] := @giusti_10_3_scalar_lp_quadratic_moment R T lam hlam _ (hTest i j).
  by exists c; split; [exact: hI | exact: sqr_ge0].
have hEach i : exists c : 'I_k -> R, forall j, I (fun x => (tv (w i j) x)^+2) (c j) /\ 0 <= c j.
  by have [c hc] := choice (hSq i); exists c.
have [c hc] := choice hEach.
pose z := \sum_(i < m) \sum_(j < k) c i j.
have hz : 0 <= z by apply: sumr_ge0=> i _; apply: sumr_ge0=> j _; exact: (hc i j).2.
have hZ : I (fun x => \sum_(i < m) \sum_(j < k) (tv (w i j) x)^+2) z.
  apply: (elliptic_finite_test_integrals_sum hlam)=> i.
  by apply: (elliptic_finite_test_integrals_sum hlam)=> j; exact: (hc i j).1.
have hZP : I (fun x => (NH (P x))^+2) z.
  apply: (measure_integral_graph_equivalent _ hZ)=> x y; rewrite !real_total_integrand_graph.
  have e0 : (NH (P x))^+2 = \sum_(i < m) \sum_(j < k) (tv (w i j) x)^+2.
    rewrite elliptic_hom_norm_square; apply: eq_bigr=> i _; apply: eq_bigr=> j _.
    by rewrite /P giusti_10_61_assembled_gradientE.
  by rewrite e0.
exists (Num.sqrt z); split; first exact: sqrtr_ge0.
split.
- rewrite sqr_sqrtr //.
  exact: ((@restricted_integral_zero_extension_iff R T mu hm U _ _ (elliptic_open_ball_measurable b rho)).1 hZ).
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have [q [hq hQ]] := @giusti_10_1_volume_load_of_square_bound R T H dot hH _ _ hBasis
  lam hlam F P a z z hF hP hA hZP (lexx _).
pose S := \sum_(i < m) \sum_(j < k) dv (Der i (Dist j)) (w i j).
have hSum : is_measure_subset_integral mu U
  (real_total_integrand (fun x => \sum_(i < m) \sum_(j < k) F x (e i) j * tv (w i j) x)) S%:E.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  exact: (giusti_10_28_weak_coordinate_distribution (hDens j) (hG i j) (w i j)).
have hEq : I (fun x => dot (F x) (P x)) S.
  have h := (@restricted_integral_zero_extension_iff R T mu hm U _ _
    (elliptic_open_ball_measurable b rho)).2 hSum.
  have ePoint x : dot (F x) (P x) =
      \sum_(i < m) \sum_(j < k) F x (e i) j * tv (w i j) x.
    rewrite (@inner_symmetric R H dot hH (F x) (P x)) /P giusti_10_61_gradient_pairing pair_bigA.
    by apply: eq_bigr=> -[i j] _ /=; rewrite mulrC.
  by apply: (measure_integral_graph_equivalent _ h)=> x y;
    rewrite !real_total_integrand_graph ePoint.
have eQ := EFin_inj (measure_integral_unique hEq hq).
by rewrite -/S eQ; exact: le_trans (ler_norm _) hQ.
Qed.
End InteriorWeakDistributionalEquation.
