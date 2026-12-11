(** Federer (1969), 4.1.28, p. 386:
    the implication (5) to (4)
    uses the preceding Radon--Nikodym theorem
    on the finite rectifiable carrier.
    This adapter applies 2.9.7, pp. 155–156,
    to the existing Euclidean centered
    derivation context and extends the
    Borel identity to every set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionExtensionSealed PartialZeroExtension
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureAbsoluteContinuity BorelRegularMeasureUP BorelMeasureAgreement
  MeasureDerivationContext FiniteEuclideanNormDerivationContext
  CenteredBallRelations MeasureDerivates DerivationExistence DerivationMeasurable
  DerivationIntegral DerivationDensityRepresentation AbsoluteContinuousPart ContinuousPartDecomposition
  MeasureDensityUP MeasureDensity MeasureDensityCover MeasureDensityTransfer DensityBorelRegular
  PartialExtendedOrderLoci MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_euclidean_absolute_continuous_density]:
    the finite-carrier form of the
    Radon--Nikodym step in 4.1.28,
    p. 386. The real representative
    and its finite integral are
    proved consequences, with no assumed
    density or selected partial derivative.
    The set-function identity holds on
    arbitrary subsets, including nonmeasurable ones. *)
Theorem finite_euclidean_absolute_continuous_density (R:realType) n
    (mu nu:set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))->\bar R):
  is_measure mu->is_borel_regular_measure mu->(mu setT < +oo)%E->
  is_measure nu->is_borel_regular_measure nu->(nu setT < +oo)%E->
  is_absolutely_continuous_measure nu mu->
  exists k:R_n R n->R,
    (forall x,0<=k x) /\ summable_real_functions mu k /\
    is_measure_density mu (real_total_integrand k) nu /\
    measure_almost_everywhere mu [set x|
      partial_function_graph
        (measure_derivate nu mu (@centered_closed_ball_relation R
          (real_norm_metric_space
            (inner_norm_real_norm (@euclidean_inner_productP R n)))))
        x (k x)%:E].
Proof.
move=>hMu hMuBorel hMuFinite hNu hNuBorel hNuFinite hAbsolute.
pose X:=real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose V:=@centered_closed_ball_relation R X.
have hContext:=@finite_euclidean_norm_centered_derivation_context R n mu
  hMu hMuBorel hMuFinite.
have hNuDerivation:is_derivation_measure nu.
  constructor;first exact:hNu.
  - exact:hNuBorel.
  - move=>A _;exact:le_lt_trans (measure_mono hNu (subsetT A)) hNuFinite.
have[_ [_ hPartIff]]:=@measure_continuous_part_decomposition R X mu nu
  (derivation_context_measure hContext) hNuDerivation.
have hPart:nu=measure_continuous_part nu mu:=hPartIff.2 hAbsolute.
pose D:=measure_derivate nu mu V.
have hMeas:=@federer_2_9_6 R X mu nu V hContext hNuDerivation.
have hFinite:=@federer_2_9_5 R X mu nu V hContext hNuDerivation.
have hPositive:measure_almost_everywhere mu (partial_extended_nonnegative_locus D).
  apply:(measure_almost_everywhere_mono hMu _ hFinite)=>x [z [hZ [hZ0 _]]].
  exists z;by split.
pose rho:=measure_with_density mu D.
have hRhoDensity:is_measure_density mu D rho:=measure_with_density_laws mu D.
have hRho:is_measure rho:=measure_density_is_measure hMu hRhoDensity hPositive.
have hRhoBorel:is_borel_regular_measure rho.
  exact:(@density_is_borel_regular R X mu rho D
    (derivation_context_measure hContext) hRhoDensity hMeas hPositive).
have hEqual:nu=rho.
  apply:(borel_regular_measures_agree hNu hRho hNuBorel hRhoBorel)=>A hA.
  rewrite hPart.
  exact:(@derivation_continuous_part_density R X mu nu V A hContext hNuDerivation
    (@borel_regular_borel_measurable R X mu hMu hMuBorel A hA)).
have hDensity:is_measure_density mu D nu by rewrite hEqual.
have hTotalNumber:nu setT\is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hNu setT));exact:hNuFinite.
pose b:=fine (nu setT).
have hTotalValue:nu setT=b%:E by rewrite /b fineK.
have hSubset:=(@federer_2_9_7 R X mu nu V setT
  hContext hNuDerivation (measure_measurable_whole hMu)).2.
rewrite -hPart hTotalValue in hSubset.
have hIntegral:is_measure_integral mu D b%:E.
  apply:(@measure_integral_graph_equivalent R X mu _ D b%:E _ hSubset)=>x z.
  exact: (@partial_function_zero_extension_on X (extended_real_line R) 0%E setT D x z Logic.I).
pose u:=@PartialFunctionExtension.value X (extended_real_line R) D 0%E.
pose k:=fun x:X=>Order.max 0%R (fine (u x)).
have hKNonnegative x : 0 <= k x by rewrite /k le_max lexx.
have hAgreement:measure_almost_equal mu D (real_total_integrand k).
  apply:(measure_almost_everywhere_mono hMu _ hFinite)=>x [z [hZ [hZ0 hZFinite]]].
  have hZNumber:z\is a fin_num by rewrite (ge0_fin_numE hZ0).
  have hU:u x=z:=@PartialFunctionExtension.laws X (extended_real_line R) D 0%E x z hZ.
  have hFine0:0<=fine z by move:hZ0;rewrite -(fineK hZNumber) lee_fin.
  exists z;split;first exact:hZ.
  apply/real_total_integrand_graph.
  by rewrite /k hU (max_r hFine0) (fineK hZNumber).
have hKIntegral:=measure_integral_almost_equal hMu hIntegral hAgreement.
have hKDensity:=measure_density_almost_equal hMu hDensity hAgreement.
have hDerivate:measure_almost_everywhere mu [set x|partial_function_graph D x (k x)%:E].
  apply:(measure_almost_everywhere_mono hMu _ hAgreement)=>x [z [hZ hKZ]].
  move/real_total_integrand_graph:hKZ=>hValue.
  subst z; exact: hZ.
exists k;split;first exact:hKNonnegative.
split;first by exists b.
by split.
Qed.
