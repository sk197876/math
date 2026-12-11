(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    Compare the actual exterior cutoff weight on the current domain
    with its continuous ambient version on the compact exterior. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentRadonSupport NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  DeformationTheoremTranslation NuDeformationWeightTransport
  MeasureUP MeasureBasic MeasureDensity MeasureDensityNullSets MeasureDensityUP
  MeasureSubsetIntegral MeasureIntegralBounds MeasureAlmostUP
  MeasureAlmostBasic MeasureFiniteClosure MeasurableFunctionUP
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  ContinuousRealIntegrandMeasurable PartialFunctionUP PartialZeroExtension
  PartialFunctionPrecomposition PartialFunctionExtensionality
  PartialExtendedOrderLoci MeasurableGraphEquivalence SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricCutWeight.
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
Local Notation spt := (@current_support R h2 n Full hFull m).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation rho := (@deformation_variation R h2 n m T hT).
Local Notation pre B := ([set x : UT | B (set_val x)]).

(** Source for [nu_deformation_integral_geometric_cut_weight_bound]:
    in the 4.2.13 exterior bound, Federer p. 410, transport any
    positive cutoff to the ambient space using 2.4.18, p. 90, and the
    support carrier from 4.1.7, p. 357. *)
Lemma nu_deformation_integral_geometric_cut_weight_bound
    (A : set UT) (B : set ET) (u : UT -> R) (w : ET -> R) :
  closed B -> continuous (w : ET -> real_line_metric R) ->
  (forall x, 0 <= w x) -> (forall x, A x -> u x = w (set_val x)) ->
  (forall x, A x -> spt T (set_val x) -> B (set_val x)) ->
  (measure_with_density mu (real_total_integrand u) A <=
    measure_with_density rho (real_total_integrand w) B)%E.
Proof.
move=> hB hw hP hOn hFar.
pose rho0 := @NormalisedCurrent.laws R h2 n m Full hFull T hT.
have [hm hR] := let h := normalised_distribution_representation_laws rho0 in
  (distribution_representation_measure h, distribution_representation_radon h).
pose wt (x : UT) := w (set_val x).
pose eta := measure_with_density mu (real_total_integrand wt).
have eA : measure_with_density mu (real_total_integrand u) A = eta A.
  rewrite /eta !measure_with_density_laws
    /measure_subset_upper_integral.
  congr (measure_upper_integral _ _).
  apply: partial_function_graph_extensionality=> x z.
  rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
  case: (pselect (A x))=> hx.
    by rewrite /wt (hOn x hx).
  tauto.
have hPos : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand wt)).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))=> x _.
  exists (wt x)%:E; split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; exact: hP.
have hEta := measure_with_density_is_measure hm hPos.
have hCont := @deformation_domain_val_continuous R n.
have hB' : @closed UT (pre B).
  exact: ((@continuous_closedP UT ET set_val).1 hCont B hB).
have hBM : measure_measurable mu (pre B).
  apply: (borel_regular_borel_measurable hm (radon_borel_regular hm hR)).
  exact: closed_borel_set hB'.
have hBEta := measure_with_density_measurable (A := pre B) hm hPos hBM.
have hSupport := @current_radon_outside_support_null R h2 n m Full hFull T hT.
have hOff : mu (A `\` pre B) = 0%E.
  apply: (measure_null_subset hm _ hSupport).
  by move=> x [hx hn] hs; apply: hn; exact: hFar x hx hs.
have hE0 := measure_density_null_set hm
  (measure_with_density_laws mu (real_total_integrand wt)) hOff.
rewrite eA /eta (hBEta A) hE0 adde0.
apply: le_trans (measure_mono hEta (@subIsetr _ _ _)) _.
rewrite (measure_with_density_laws mu _ (pre B)).
rewrite (measure_with_density_laws rho _ B).
have hWtC : continuous (wt : UT -> real_line_metric R).
  move=> x; exact (@continuous_comp UT ET (real_line_metric R) set_val w x
    (hCont x) (@hw (set_val x))).
have hMeas := continuous_real_integrand_measurable hm
  (radon_borel_regular hm hR) hWtC.
have hEq : partial_function_precompose (set_val : UT -> ET)
    (real_total_integrand w) = real_total_integrand wt.
  apply: partial_function_graph_extensionality=> x z.
  change (partial_function_graph (real_total_integrand w) (set_val x) z <->
    partial_function_graph (real_total_integrand wt) x z).
  by rewrite !real_total_integrand_graph.
have hM' : is_measure_measurable_function mu
    (partial_function_precompose (set_val : UT -> ET)
      (real_total_integrand w)).
  by rewrite hEq.
have hP' : measure_almost_everywhere mu (partial_extended_nonnegative_locus
    (partial_function_precompose (set_val : UT -> ET)
      (real_total_integrand w))).
  by rewrite hEq.
rewrite /deformation_variation
  (@nu_deformation_subset_pushforward_upper_integral R UT ET mu hm
    set_val (real_total_integrand w) B hBM hM' hP') hEq.
exact: lexx.
Qed.
End NuGeometricCutWeight.
