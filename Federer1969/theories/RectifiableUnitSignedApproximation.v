(** Federer (1969), 4.1.28, p. 386. Choose a single compact
    chart in the domain of the original simple unit field, compute
    both differential sign sets and the exact original residual mass.
    Points where the given partial field is undefined are excluded
    before the chart is chosen. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient FiniteCoordinates
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLinearMaps EuclideanClosedSupportTubeNorm FiniteNormEquivalence
  HomeomorphismUP InnerExterior InnerExteriorPositivity ExteriorGrading ExteriorIndices FiniteExteriorPowers
  FiniteOrdinalBasis LinearBasis ExteriorNorm AssociatedSubspace AlternatingForms AlternatingPairing
  EuclideanDifferentialOrientationContinuity RectifiableChartDifferentialSigns RectifiableChartSignedImage
  RectifiableLargeUnivalentChart RectifiableUnitResidualActionMass CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentMassSealed CurrentDensityAction CurrentOpenRestriction
  CurrentOpenTotalDensityArithmetic CurrentCarrierTotalField CurrentPartialDensityTotalRepresentative
  LipschitzUP LipschitzBasic MetricLipschitzCompactImage CharacteristicFunctionSealed
  MeasureUP MeasureSplit MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureAlmostSubsetBound MeasurableFunctionUP MeasureLpMembershipUP
  MeasurablePostcomposition MeasurableGraphEquivalence BorelFunctionBasic
  HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP MeasureApproximateTangentUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP PartialFunctionSourcePostcomposition
  MeasureIntegralUP SummableRealFunctionUP ExtendedRealOrderTopology PairingLinear
  BorelRegularMeasureUP TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OriginalUnitApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation MX := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m))).
Local Notation MY := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation IY := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation V := (exterior_power Y m).
Local Notation c2 := (euclidean_two_nonzero R).
Local Notation hE := (@exterior_inner_productP R c2 Y
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Local Notation EI := (inner_metric_space hE).
Local Notation EN := (exterior_norm c2 (@euclidean_inner_productP R n)).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation H := (@hausdorff_measure R IY m).
Variable U : set Y.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation restrict := (@current_open_restriction R h2 n m U Full hU hFull (fun _ _ => Logic.I)).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable T : @current_space R h2 n U hU m.
Variable B : set Y.
Hypothesis hB : measure_measurable H B.
Hypothesis hRect : @is_measure_m_rectifiable R IY H m B.
Hypothesis hBU : B `<=` U.
Variable eta : partial_function Y (real_norm_metric_space hVN).
Local Notation gamma := (measure_restrict H B).
Hypothesis hLp : is_measure_lp_function gamma 1%R eta.
Hypothesis hAction : forall phi : @current_test_space R h2 n U hU m,
  is_measure_integral gamma (partial_function_source_postcompose eta
    (fun y v => ((pairing v (@current_test_value R h2 n U hU m phi y))%:E
      : extended_real_line R))) (@current_value R h2 n U hU m T phi)%:E.
Local Notation PB := (measure_approximate_tangent_cone hNY gamma m).
Local Notation Good := [set y | exists v : V, partial_function_graph eta y v /\
  simple v /\ EN v = 1 /\ PB y = [set z | FedererSimple.T v z]].
Hypothesis hUnit : measure_almost_everywhere_on H B Good.

(** Source for [rectifiable_unit_signed_approximation]: the three
    displays in the unit case of 4.1.28, p. 386. The same C and f
    give the exact small residual and both signed pushforwards.
    Every defined value of the original partial density is preserved
    on B. The chosen chart lies entirely in its original domain. *)
Theorem rectifiable_unit_signed_approximation (epsilon : R) :
  (0 < m)%N -> 0 < epsilon ->
  exists xi : Y -> V,
    (forall y v, B y -> partial_function_graph eta y v -> xi y = v) /\
    exists (C : set X) (f : X -> Y) (hc : @compact MX C)
      (hf : @is_metric_lipschitz R MX MY setT f)
      (hMeas : is_measure_measurable_function H (partial_function_total (fun y => (xi y : EI)))),
      (forall a b, C a -> C b -> f a = f b -> a = b) /\ f @` C `<=` B /\
      (forall s a, @rectifiable_chart_differential_sign R m n C f xi s a <->
        C a /\ exists D : Hom X Y, exists v : V, has_norm_differential NX NY setT f a D /\
        injective D /\ partial_function_graph eta (f a) v /\
        euclidean_differential_orientation D = s *: v) /\
      let image := @rectifiable_chart_sign_image R h2 m n C f xi hc hf hMeas in
      let P := image 1 - image (-1) in
      @current_open_total_density_action R h2 n m U hU H
        (fun y => @CharacteristicFunction.value R Y (f @` C) y *: xi y) (restrict P) /\
      M (T - restrict P) = H (B `\` (f @` C)) /\ (H (B `\` (f @` C)) < epsilon%:E)%E.
Proof.
move=> hm he.
have hH := @hausdorff_measure_is_measure R IY m.
have hG := measure_restrict_is_measure hH B.
have [g [hg [hGLp hGAct]]] := @current_partial_density_total_representative R h2 n m
  U hU gamma hG eta T hLp hAction.
have [xi [hon [hoff [hXiLp hTrans]]]] :=
  @current_carrier_total_field R h2 n m H hH B hB g hGLp.
have hOriginal y v : B y -> partial_function_graph eta y v -> xi y = v.
  move=> hy hv; exact: eq_trans (@hon y hy) (@hg y v hv).
exists xi; split; first exact: hOriginal.
have hXiAct : @current_open_total_density_action R h2 n m U hU H xi T.
  move=> phi.
  pose k := fun y (v : V) => pairing v (@current_test_value R h2 n U hU m phi y).
  have hk y : k y 0 = 0 by rewrite /k -pairing_leftE linear0.
  exact: (hTrans k hk _).1 (hGAct phi).
pose bad := B `\` Good.
pose clean := B `\` bad.
have hBad : H bad = 0%E := hUnit.
have hClean : measure_measurable H clean :=
  measure_measurable_difference hH hB (measure_null_measurable hH hBad).
have hCB : clean `<=` B by move=> y [hy _].
have hGood y : clean y -> Good y.
  move=> [hy hn]; apply: contrapT => h; apply: hn; by split.
have hCleanRect : @is_measure_m_rectifiable R IY H m clean.
  split; last exact: le_lt_trans (measure_mono hH hCB) hRect.2.
  have [hh [W [hw hcar]]] := hRect.1.
  split; first exact: hh.
  exists W; split; first exact: hw.
  apply: (measure_null_subset hH _ hcar) => y [hy hn]; by split; first exact: (@hCB y hy).
have [C [f [hc [hf [hi [hImage hSmall]]]]]] :=
  @rectifiable_large_univalent_chart R m n clean epsilon hm hCleanRect hClean he.
have hEB := subset_trans hImage hCB.
have hMap a : C a -> (f @` C) (f a) by move=> ha; exists a.
have hGeometry : measure_almost_everywhere_on H B [set y | simple (xi y) /\
  EN (xi y) = 1 /\ PB y = [set z | FedererSimple.T (xi y) z]].
  apply: (measure_null_subset hH _ hUnit) => y [hy hn]; split; first exact: hy.
  move=> [v [hv [hs [hu hp]]]]; apply: hn.
  split; first by rewrite (@hOriginal y v hy hv).
  split; by rewrite (@hOriginal y v hy hv).
pose e := @finite_e_lambda R n Y (@coordinate_basis R n) m.
have hBasis := @finite_e_lambda_basis R n Y (@coordinate_basis R n) (@coordinate_basisP R n) c2 m.
pose b := fun i : 'I_#|{:Lambda n m}| => e (enum_val i).
have hb : is_basis b := finite_ordinal_basis hBasis.
have hXiMeas : is_measure_measurable_function H (partial_function_total (fun y => (xi y : EI))).
  have hId := homeomorphism_inverse_continuous
    (@finite_norm_inner_homeomorphism R V _ hE _ b hb (@current_vector_mass R h2 n m) hVN).
  have hPre := measurable_function_borel_postcomposition hH hXiLp.2.1.1
    (continuous_borel_function hId).
  apply: (measurable_function_graph_equivalent _ hPre) => y v.
  change ((exists w : V, xi y = w /\ w = v) <-> xi y = v).
  split.
  - by move=> [w [hXiW hWV]]; exact: eq_trans hXiW hWV.
  - move=> hv; exists (xi y); by split.
exists C, f, hc, hf, hXiMeas; split; first exact: hi.
split; first exact: hEB.
split.
- move=> s a; split.
  + move=> [ha [D [hd [hin hSide]]]].
    have [v [hv _]] := @hGood (f a) (@hImage _ (@hMap a ha)).
    split; first exact: ha.
    exists D, v; split; first exact: hd.
    split; first exact: hin.
    split; first exact: hv.
    by rewrite -(@hOriginal (f a) v (@hEB _ (@hMap a ha)) hv).
  + move=> [ha [D [v [hd [hin [hv hSide]]]]]].
    split; first exact: ha.
    exists D; split; first exact: hd.
    split; first exact: hin.
    by rewrite (@hOriginal (f a) v (@hEB _ (@hMap a ha)) hv).
pose image := @rectifiable_chart_sign_image R h2 m n C f xi hc hf hXiMeas.
pose P := image 1 - image (-1).
have hSigned := @rectifiable_chart_signed_image R h2 m n B C f xi hc hf hi hEB hB
  hRect.2 hXiMeas hGeometry.
have hRestricted := @current_open_total_density_restriction R h2 n m U hU H
  (fun y => @CharacteristicFunction.value R Y (f @` C) y *: xi y) P hSigned.
split; first exact: hRestricted.
have hUnitXi : measure_almost_everywhere_on H B [set y | simple (xi y) /\ EN (xi y) = 1].
  apply: (measure_null_subset hH _ hGeometry) => y [hy hn]; split; first exact: hy.
  by move=> [hs [hu _]]; apply: hn; split.
have hfC : @is_metric_lipschitz R MX MY C f.
  have [l [hl hbnd]] := hf; exists l; split; first exact: hl.
  exact: (@metric_lipschitz_bound_restrict R MX MY setT C f l (fun _ _ => Logic.I) hbnd).
have hCompact := @metric_lipschitz_compact_image R MX MY C f hc hfC.
have hCompactI := (@inner_norm_compact_topology_iff R Y (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) (f @` C)).2 hCompact.
have hMeasE := @borel_regular_borel_measurable R IY H hH (@hausdorff_measure_borel_regular R IY m) (f @` C)
  (closed_borel_set (compact_closed (@metric_hausdorff R IY) hCompactI)).
split.
- exact: (@rectifiable_unit_residual_action_mass R h2 n m U hU B (f @` C) xi hB hRect
    hBU hXiLp hoff hUnitXi hMeasE T (restrict P) hXiAct hRestricted).
have hCompare : (H (B `\` (f @` C)) <= H (clean `\` (f @` C)))%E.
  apply: (@measure_almost_subset_bound R Y H hH (B `\` (f @` C)) (clean `\` (f @` C))).
  have hCleanOff : measure_almost_everywhere H (~` bad).
    by rewrite /measure_almost_everywhere setCK.
  apply: (measure_almost_everywhere_mono hH _ hCleanOff) => y hnb [hy hfcy].
  split; last exact: hfcy.
  by split.
exact: le_lt_trans hCompare hSmall.
Qed.
End OriginalUnitApproximation.
