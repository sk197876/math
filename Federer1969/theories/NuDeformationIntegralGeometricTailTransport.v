(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    The ordinary mass tail in the original coordinates is controlled
    by the weighted sublevel in the rotated and dilated cubical chart. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentIntegrationCriterion CurrentSlicesUP CurrentSliceNormal
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP RadonMeasureUP EuclideanAdditiveGroup
  AdmissibleDeformationUP IntegralGeometricDeformationMap
  IntegralGeometricDeformationChoice CubicalRetraction
  CubicalRetractionIntegralWeight DeformationTheoremTranslation
  NuDeformationWeightTransport MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureDensity MeasureSubsetIntegral MeasureIntegralBounds
  MeasurePushforward PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialZeroExtension PartialExtendedOrderLoci
  MeasurableFunctionUP SummableRealFunctionUP MeasureUpperIntegralScale
  MeasureUpperIntegralMonotone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricTailTransport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Variable g : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Hypothesis hmn : (m < n)%N.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation v := (integral_geometric_weight g eps a m).
Local Notation hv := (integral_geometric_weight_admissible hg heps a hmn).
Local Notation sup r := (@current_slice_strict_superlevel R n Full v r).
Local Notation u := (@cubical_retraction_weight R n m).
Local Notation W := (@cubical_weight_power R n m).
Local Notation w := (partial_function_total (fun x : ET => W (a + x))).
Local Notation G := (fun z : UT => Phi (set_val z)).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation rho := (@deformation_variation R h2 n m T hT).
Local Notation psi := (measure_with_density mu (real_total_integrand
  (fun x : UT => admissible_weight_power v m (set_val x)))).

(** Source for [nu_deformation_integral_geometric_tail_transport]:
    the normalized weight v in Federer 4.2.13, p. 410, transforms the
    tail mass estimate of 4.2.2, p. 397, into the cubical weight
    integral of 4.2.7, p. 404, by 2.4.18, p. 90. *)
Lemma nu_deformation_integral_geometric_tail_transport (r : R) :
  (psi (sup 0%R `&` ~` sup r) <= (n%:R ^+ m)%:E *
    measure_subset_upper_integral (measure_pushforward Phi rho)
      [set y : ET | (u (a + y) <= n%:R * r)%R] w)%E.
Proof.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hmn.
have hnR : (0 : R) < n%:R by rewrite ltr0n.
have [hm hR] := let h := normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT) in
  (distribution_representation_measure h, distribution_representation_radon h).
pose A := sup 0%R `&` ~` sup r.
pose B := [set y : ET | u (a + y) <= n%:R * r].
pose B0 := G @^-1` B.
have eB : B0 = @current_slice_closed_sublevel R n Full v r.
  apply/seteqP; split=> x.
    change (u (a + Phi (set_val x)) <= n%:R * r -> v (set_val x) <= r).
    by rewrite /integral_geometric_weight ler_pdivrMr // mulrC.
  change (v (set_val x) <= r -> u (a + Phi (set_val x)) <= n%:R * r).
  by rewrite /integral_geometric_weight ler_pdivrMr // mulrC.
have hBM : measure_measurable mu B0.
  rewrite eB; exact: (@current_slice_closed_sublevel_measurable R h2 n
    Full hFull v (@admissible_weight_continuous R n v hv) m T hT r).
have hG : continuous G.
  move=> x.
  exact (@continuous_comp UT ET ET set_val Phi x
    (@deformation_domain_val_continuous R n x)
    (@integral_geometric_chart_continuous R n g hg eps heps (set_val x))).
pose w0 := partial_function_precompose G w.
have hW : is_measure_measurable_function mu w0.
  apply: (@cubical_weight_power_measurable R n UT mu hm
    (fun z : UT => (a + G z : ET)) m).
    exact: radon_open_measurable hR.
  move=> z; exact (@continuous_comp UT ET ET G (euclidean_translation a) z
    (@hG z) (@euclidean_translation_continuous R n a (G z))).
have hP : measure_almost_everywhere mu (partial_extended_nonnegative_locus w0).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))=> z _.
  by exists (W (a + G z)); split; last exact: cubical_weight_power_ge0.
have eMu : measure_pushforward Phi rho = measure_pushforward G mu by [].
rewrite measure_with_density_laws eMu.
rewrite (@nu_deformation_subset_pushforward_upper_integral R UT ET mu hm
  G w B hBM hW hP).
rewrite /measure_subset_upper_integral -(measure_upper_integral_positive_scale
  hm); last by rewrite exprn_gt0.
apply: (measure_upper_integral_monotone hm).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=> x _.
pose c : R := n%:R ^+ m.
pose b := W (a + G x).
case: (pselect (A x))=> [hx|hnx].
- have [hPos hBound] := hx.
  have hB : B0 x.
    rewrite eB; change (v (set_val x) <= r).
    by rewrite leNgt; apply/negP.
  have hU : 0 < u (a + G x).
    by rewrite -(integral_geometric_weight_pos g eps a hmn).
  exists (admissible_weight_power v m (set_val x))%:E, (c%:E * b)%E.
  split.
    apply/partial_function_zero_extension_graph; left; split=> //.
    exact/real_total_integrand_graph.
  split.
    exists b; split=> //; apply/partial_function_zero_extension_graph.
    by left.
  rewrite /b /cubical_weight_power gt_eqF // -exprVn -EFinM lee_fin.
  by rewrite integral_geometric_weight_power.
case: (pselect (B0 x))=> hx.
- exists 0%E, (c%:E * b)%E; split.
    by apply/partial_function_zero_extension_graph; right.
  split.
    exists b; split=> //; by apply/partial_function_zero_extension_graph; left.
  apply: mule_ge0; last exact: cubical_weight_power_ge0.
  by rewrite lee_fin /c exprn_ge0 ?ler0n.
exists 0%E, 0%E; split.
  by apply/partial_function_zero_extension_graph; right.
split; last exact: lexx _.
exists 0%E; rewrite mule0; split=> //.
by apply/partial_function_zero_extension_graph; right.
Qed.
End NuGeometricTailTransport.
