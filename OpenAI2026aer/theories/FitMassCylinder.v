(** OpenAI (2026), Lemma 7.1. Mass comparison on the restricted bundle *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection FitProjectionMatrix FitGramFormula FitProjectionTrace FitProjectionComplex FitMeanTrace GluedMinimal
  FitWeight FitWiener FitCharacter FitConjugate FitIteration FitMatrix FitMetric FitMetricReal
  FitLaplacian FitGraphJets FitMinimalEquation FitGraphReality FitRealIteration FitVector FitColumns.
From Federer Require Import NormRegularityLocal.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From OpenAI2026aer Require Import FitGraphMinimal FitBlockComplex FitGraphFlux FitEvaluation
  FitDriftFormula.
From Federer Require Import ComplexModulus.
From OpenAI2026aer Require Import FitGraphValues FitBlockCoordinates FitBlockBound
  FitBlockFormula FitBlockModes.
From mathcomp Require Import constructive_ereal ereal.
From Federer Require Import MetricSubsetBackground MeasureUP MeasureBasic MeasureAlmostUP
  MeasureRestriction RadonMeasureUP EuclideanCoordinateMetric.
From Allard Require Import AllardVarifolds AllardLocalVarifolds.
From OpenAI2026aer Require Import FitFields FitDominated FitGraphDisplacement FitPlaneWeight
  FitGraphPlanes FitRawProjected FitProjectedData FitFieldPrices FitProjectedModes FitEqual.
From Federer Require Import MeasureSupportUP MeasureSupport RealMetricBackground
  RadonCompactRestriction NormRegularityOperations.
From Allard Require Import AllardLocalLimitStationary AllardLocalFirstVariation.
From OpenAI2026aer Require Import BundleCut FitBundleProjected FitBundleBalance FitBundleFields
  FitEnergyCarrier FitRowEstimate FitContinuousAction FitIntegratedSeries FitMeasure.
From Federer Require Import MeasureIntegralUP SummableRealFunctionUP.
From OpenAI2026aer Require Import FitPatchData FitMassColumns FitMassStationarity
  FitMassProfile FitMassTransport.
From Allard Require Import AllardCompactnessStatement.
From Federer Require Import RadonBorelRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassCylinder.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation ip d := (@euclidean_inner_product R d).
Local Notation bil d := (inner_bilinear (IP d)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Local Notation L0 := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L0 -> GB).
Local Notation pos := (fun z : L0 => pt (inc z)).
Local Notation P0 z := (set_val (inc z).2 : Hom (E n) (E n)).
Local Notation u d := (j (e m d)).
Variables (a0 : E n) (y : E m) (s : R).
Local Notation h := (fun z : L0 => (s^-1 *: (p (pos z-a0)-y) : X m)).
Variables (varifold : set L0 -> \bar R) (O D K : set (X n)).
Local Notation cut := (pos @^-1` D).
Local Notation mu := (@local_varifold_weight R n m U varifold).
Local Notation var0 := (@allard_local_total_first_variation R n m U varifold U = 0%E).
Hypotheses (ou : open U) (var : allard_local_varifold varifold) (stationary : var0)
  (ow : open O) (wg : O `<=` D) (gu : D `<=` U)
  (cd : compact D) (ck : compact K) (kw : K `<=` O).
Local Notation carrier := [set x : L0 | measure_support mu (pos x) /\ D (pos x)].
Local Notation bundle := (measure_restrict varifold cut).
Local Notation arg x := (s^-1 *: (p (x-a0)-y)).
Hypothesis sp : 0 < s.
Variables (F0 : H) (jet : E n -> P) (chi : L0 -> R).
Variables (mass cost theta C : R).
Local Notation u0 := (fun d => u d + i (F0 (e m d))).
Local Notation w := (fun (z : L0) d => p (P0 z (u0 d))).
Local Notation gap := (fun z : L0 => chi z * inner_norm (@euclidean_hom_inner_productP R n n)
  (P0 z-Q (jet (pos z)))).
Local Notation dom := (@aer_fit_dominated R L0 bundle carrier).
Local Notation int f a := (is_measure_integral bundle (real_total_integrand f) a%:E).
Local Notation half := (1/2:R).
Local Notation price := (m%:R*(1+74)*(theta*mass+(1+C)*cost)).
Hypotheses (mp : (0 < m)%N) (total : bundle setT = mass%:E)
  (massp : 0 <= mass) (tp : 0 <= theta) (cp : 0 <= C) (dp : 0 <= cost)
  (gp : forall x, carrier x -> 0 <= chi x) (gd : dom gap cost)
  (bound : forall x, carrier x -> N m (h x) <= 148 ->
    chi x = 1 /\ forall d, N l ((jet (pos x)).1 (e m d)) <= C /\
      N l (F0 (e m d)-(jet (pos x)).1 (e m d)) <= theta)
  (off : forall x, measure_support mu x -> D x -> ~ K x -> 148 < N m (arg x)).


(** Source for [aer_fit_mass_cylinder]: blueprint ce:fit.
    Use the lifts of the horizontal basis at the centre to
    test stationarity. The variation of the slope and the
    integral of the gap control the error on the cylinder. *)
Theorem aer_fit_mass_cylinder (f : E m -> R) :
  @aer_fit_test R m 1%N f ->
  exists I0 I1, [ /\ int (fun x => f (half*:h x)) I0, int (fun x => f (h x)) I1 &
    `|I1-half^+m*I0| <= price ].
Proof.
move=> [reg radius].
have [L1 prof] := @aer_fit_mass_profile_test R m f 74 reg radius.
have cut0 := @allard_local_compact_preimage R n m U D cd gu.
have mg := @radon_compact_measurable R L0 varifold var.1 var.2 cut cut0.
have hm := measure_restrict_is_measure var.1 cut.
have hr := radon_measure_compact_restriction var.1 var.2 cut0.
have carried : bundle (~` cut) = 0%E.
  have nil : cut `&` (~` cut) = set0.
    by apply/seteqP; split=> x // [in0 no]; exact (no in0).
  by rewrite /measure_restrict nil (measure_empty var.1).
have full := @aer_fit_support_carrier R m l U varifold D var.
have ch := @aer_fit_bundle_base R m l U p a0 y s.
have nonneg x (cx : carrier x) : 0 <= gap x :=
  mulr_ge0 (@gp x cx) (inner_norm_nonnegative _ _).
have le x (cx : carrier x) (nx : N m (h x) <= 148) d :
    N m (w x d-e m d) <= theta+(1+C)*gap x.
  have [one slope] := @bound x cx nx.
  have [size osc] := slope d.
  rewrite one mul1r mulrC.
  exact (@aer_fit_mass_column R m l T p q frame (inc x).2 (jet (pos x)) F0 d C theta size osc).
have stat := @aer_fit_mass_stationarity R n m U varifold O D K ou var stationary
  ow wg gu mg ck kw p a0 y s sp f L1 u0 prof off.
exact (@aer_fit_mass_transport R m f L1 prof L0 bundle mass cut hm hr total cut0 carried
  h ch carrier w gap theta C cost mp full massp tp cp dp nonneg gd le stat).
Qed.
End FitMassCylinder.
