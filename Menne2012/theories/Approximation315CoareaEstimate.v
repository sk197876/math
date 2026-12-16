(** Menne (2010), proof of Lemma 3.15(3), p. 393.
    Compare mass with the projection Jacobian on the good set,
    then bound the coarea integral by the full and short fibres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness NormMetric Hom
  EuclideanProjectionMetric EuclideanProjectionSpace EuclideanClosedBallCompact
  MetricSubsetBackground MetricClosedBalls MetricDensities CoveringFamilyLaws MetricBoundedClosureLaws
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanHausdorffLebesgue
  EuclideanBoundedRectifiability HausdorffMeasure RectifiableSetUP
  RectifiableElementary MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward MeasureScaleIntegral MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureFiniteAdditivity RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP BorelRegularRestriction StructureEuclideanFiniteRadon
  EuclideanAdditiveGroup SubgraphProjectedRadon
  TopologicalBorel BorelFamilyBasic ContinuousBorelPreimages MappingMultiplicity
  CharacteristicFunctionUP CharacteristicFunctionSealed NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalWeightRegularity.
From Menne2012 Require Import Lemma57Statement Approximation315Function Approximation315Null
  Approximation315CoareaCompact Approximation315Coarea NaturalFibreMultiplicity
  FibreDensityMeasurability DefectCoareaFibreIntegral DefectCoareaBorelExtension
  DefectBaseMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoareaEstimate.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R Y n).
Variable p : orthogonal_projection_metric_space R (n+m) n.
Local Notation pmap := (euclidean_projection_linear p).
Local Notation f := (pmap : X -> Y).
Local Notation P := (hom_of_linear pmap).
Variable U : set X.
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (@menne_3_15_local_jacobian_measure R (n+m) n p U V).
Local Notation density := (@menne_natural_density_value R XN mu n).
Local Notation fibre_sum E := (@menne_natural_fibre_sum R X Y f E density).
Variables (C B : set X) (Q : nat) (a : X) (r : R).
Local Notation A := (C `\` B).
Local Notation D := (@metric_closed_ball R Y (f a) r).
Local Notation full := (@menne_3_15_Y R n m mu P A Q a r).
Local Notation short := (@menne_3_15_Z R n m P U V A Q a r).
Local Notation exceptional := (D `\` (full `|` short)).

(** Source for [menne_3_15_coarea_estimate]: Menne (2010), proof of
    Lemma 3.15(3), p. 393. The coefficient is supplied by the
    comparison of the two measures on the good set. *)
Theorem menne_3_15_coarea_estimate (c : R) :
  open U -> is_local_integral_varifold V -> (mu U < +oo)%E ->
  (0 < Q)%N -> 0 <= r -> 0 < c <= 1 ->
  borel_set C -> borel_set B -> B `<=` C -> C `<=` U ->
  (forall x, C x -> D (f x)) ->
  measure_measurable L full -> measure_measurable L short -> L exceptional = 0%E ->
  (forall E, borel_set E -> E `<=` A -> (c%:E * mu E <= nu E)%E) ->
  forall W : set Y,
    (c%:E * mu (C `&` (f @^-1` W)) <=
      mu (B `&` (f @^-1` W)) + (Q%:R)%:E * L (full `&` W) +
        (Q.-1%:R)%:E * L (short `&` W))%E.
Proof.
move=> open_U integral_V finite_U Q0 r0 /andP [c0 c1]
  borel_C borel_B B_C C_U projected_C measurable_full measurable_short null_N lower.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have regular_mu := allard_local_weight_borel_regular open_U integral_V.1.
have measure_L := euclidean_lebesgue_is_measure R n.
have radon_L := euclidean_lebesgue_radon R n.
have regular_L := euclidean_lebesgue_borel_regular R n.
have cont_f : continuous (f : X -> Y) := @euclidean_projection_continuous R (n+m) n p.
have eq_HL : H = L by apply: funext=> S; exact: (euclidean_hausdorff_spherical_lebesgue S).1.
have compact_D := @euclidean_closed_metric_ball_compact R n (f a) r.
have finite_D := @radon_compact_finite R Y L radon_L D compact_D.
have full_D : full `<=` D by move=> y [].
have short_D : short `<=` D by move=> y [].
have finite_full := le_lt_trans (measure_mono measure_L full_D) finite_D.
have finite_short := le_lt_trans (measure_mono measure_L short_D) finite_D.
have [measure_full regular_full] := menne_defect_base_restriction_regular measurable_full finite_full.
have [measure_short regular_short] := menne_defect_base_restriction_regular measurable_short finite_short.
pose bad := measure_restrict mu B.
have measure_bad := measure_restrict_is_measure measure_mu B.
have radon_bad : is_radon_measure bad.
  apply: (@structure_euclidean_finite_borel_radon R (n+m) bad measure_bad).
  - exact: (@borel_regular_restrict_borel R X mu measure_mu regular_mu B borel_B).
  - rewrite /bad /measure_restrict setIT.
    exact: le_lt_trans (measure_mono measure_mu (subset_trans B_C C_U)) finite_U.
have regular_bad : is_borel_regular_measure (measure_pushforward f bad).
  pose K j := @metric_closed_ball R X 0 (j%:R).
  apply: (@radon_compact_cover_pushforward_borel_regular R X Y bad measure_bad radon_bad
    f cont_f (@metric_hausdorff R Y) (@euclidean_locally_compact R n) K).
  - by move=> j; exact: euclidean_closed_metric_ball_compact.
  - move=> x _; have d0 := @mdist_ge0 R X 0 x.
    exists (Num.bound (mdist (0 : X) x)); first exact: I.
    exact: ltW (archi_boundP d0).
pose base_mass := measure_pushforward f (measure_restrict mu C).
pose scaled := measure_scale c base_mass.
have measure_base := measure_pushforward_is_measure f (measure_restrict_is_measure measure_mu C).
have measure_scaled := measure_scale_is_measure measure_base c0.
apply: (@menne_defect_coarea_borel_extension R Y scaled (measure_pushforward f bad)
  (measure_restrict L full) (measure_restrict L short) Q measure_scaled
  (measure_pushforward_is_measure f measure_bad) measure_full measure_short
  regular_bad regular_full regular_short).
move=> W borel_W.
pose W0 := W `&` D.
pose E := A `&` (f @^-1` W).
pose F := full `&` W.
pose S := short `&` W.
pose Cb := B `&` (f @^-1` W).
have E_A : E `<=` A by move=> x [].
have E_U : E `<=` U by move=> x [[cx _] _]; exact: C_U x cx.
have borel_E : borel_set E.
  apply: (borel_family_binary_intersection (borel_sets_family X)
    (borel_set_difference borel_C borel_B)).
  exact: (continuous_borel_preimage cont_f borel_W).
have borel_D := closed_borel_set (@metric_closed_ball_closed R Y (f a) r).
have borel_W0 := borel_family_binary_intersection (borel_sets_family Y) borel_W borel_D.
have meas_W := @borel_regular_borel_measurable R Y L measure_L regular_L W borel_W.
have meas_W0 := @borel_regular_borel_measurable R Y L measure_L regular_L W0 borel_W0.
have meas_F := measure_measurable_intersection measure_L measurable_full meas_W.
have meas_S := measure_measurable_intersection measure_L measurable_short meas_W.
have W0_D : W0 `<=` D by move=> y [].
have rectifiable_W0 : is_measure_m_rectifiable H n W0.
  split; last by rewrite eq_HL; exact: le_lt_trans (measure_mono measure_L W0_D) finite_D.
  split; first exact: hausdorff_measure_is_measure.
  exists W0; split; last by rewrite /measure_almost_included setDv measure_empty //; exact: hausdorff_measure_is_measure.
  apply: rectifiable_countably_rectifiable.
  exact: euclidean_bounded_identity_rectifiable
    (metric_bounded_subset W0_D (@covering_closed_ball_bounded R Y (f a) r r0)).
have finite_F : L F \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_L F)).
  exact: le_lt_trans (measure_mono measure_L (@subIsetl Y full W)) finite_full.
have finite_S : L S \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_L S)).
  exact: le_lt_trans (measure_mono measure_L (@subIsetl Y short W)) finite_short.
have coarea := @menne_3_15_coarea R (n+m) n p U V E W0 (leq_addr m n)
  open_U integral_V borel_E E_U rectifiable_W0 (ltac:(by rewrite eq_HL))
  (fun x hx => conj hx.2 (projected_C x hx.1.1)).
have count_bound : measure_almost_everywhere_on L W0 [set y |
    (fibre_sum E y <=
      ((Q%:R : R) * (@CharacteristicFunction.value R Y F y) +
        ((Q%:R : R)-1) * (@CharacteristicFunction.value R Y S y))%:E)%E].
  apply: (measure_null_subset measure_L _ null_N)=> y [Wy no_bound].
  split; first exact: Wy.2.
  have fibres : mapping_fibre f E y = mapping_fibre f A y.
    apply/seteqP; split=> x; first by move=> [[Ax _] eq]; split.
    move=> [Ax eq]; split; last exact: eq.
    split; first exact: Ax.
    by change (W (f x)); rewrite eq; exact: Wy.1.
  have fibre_count (natural : forall x, mapping_fibre f A y x ->
      menne2012_natural_density mu x) :
      fibre_sum E y = nonnegative_sum (mapping_fibre f A y) (upper_metric_density n mu).
    have densityE : @menne_natural_density_value R X mu n = density by [].
    have sumE := @menne_3_15_fibre_sum_value R n m P U V A y natural.
    rewrite /menne_natural_fibre_sum fibres -densityE.
    exact: esym sumE.
  move=> [hy|hy]; apply: no_bound;
    change (is_true (fibre_sum E y <=
      ((Q%:R : R) * (@CharacteristicFunction.value R Y F y) +
        ((Q%:R : R)-1) * (@CharacteristicFunction.value R Y S y))%:E)%E).
  - have hFy : F y := conj hy Wy.1.
    have hSy : ~ S y.
      move=> [h _]; have both : (full `&` short) y := conj hy h.
      by move: both; rewrite menne_3_15_YZ_disjoint.
    rewrite (fibre_count hy.2.2) hy.2.1.
    by rewrite (characteristic_on_set (@CharacteristicFunction.laws R Y F) hFy)
      (characteristic_off_set (@CharacteristicFunction.laws R Y S) hSy) mulr1 mulr0 addr0.
  - have hSy : S y := conj hy Wy.1.
    have hFy : ~ F y.
      move=> [h _]; have both : (full `&` short) y := conj h hy.
      by move: both; rewrite menne_3_15_YZ_disjoint.
    rewrite (fibre_count hy.2.2).
    by rewrite (characteristic_on_set (@CharacteristicFunction.laws R Y S) hSy)
      (characteristic_off_set (@CharacteristicFunction.laws R Y F) hFy) mulr1 mulr0 add0r; exact: hy.2.1.
have upper := @menne_defect_coarea_fibre_integral_bound R Y L Q W0 F S
  (fibre_sum E) (nu E) (fine (L F)) (fine (L S)) measure_L Q0
  (esym (fineK finite_F)) (esym (fineK finite_S)) meas_F meas_S coarea count_bound.
have measurable_E := allard_local_weight_borel_measurable integral_V.1 borel_E.
have disjoint_EB x : E x -> Cb x -> False by move=> [[_ nx] _] [Bx _]; exact: nx Bx.
have pieces : C `&` (f @^-1` W) = E `|` Cb.
  apply/seteqP; split=> x.
  - move=> [Cx Wx]; case: (pselect (B x))=> bx; [right | left]; by split=> //; split.
  - by move=> [[[Cx _] Wx]|[Bx Wx]]; split=> //; exact: B_C x Bx.
have c1E : (c%:E <= 1)%E by rewrite lee_fin.
have bad_bound := lee_wpmul2r (measure_nonnegative measure_mu Cb) c1E.
rewrite mul1e in bad_bound.
have finite_Cb : mu Cb \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu Cb)).
  apply: le_lt_trans _ finite_U.
  by apply: (measure_mono measure_mu)=> x [Bx _]; exact: C_U x (B_C x Bx).
have QE : ((Q%:R : R)-1) = Q.-1%:R by rewrite -subn1 natrB.
rewrite QE EFinD !EFinM !fineK // in upper.
change (is_true ((c%:E * mu (C `&` (f @^-1` W))) <=
  mu Cb + (Q%:R)%:E * L F + (Q.-1%:R)%:E * L S)%E).
rewrite pieces (measure_disjoint_union measurable_E disjoint_EB).
rewrite muleDr; [|exact: fin_numE | exact: fin_num_adde_defl _ finite_Cb].
have bound := leeD (le_trans (lower E borel_E E_A) upper) bad_bound.
by rewrite -addeA [in leRHS]addeC; exact: bound.
Qed.

End CoareaEstimate.
