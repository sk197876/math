(** OpenAI (2026), Lemma 7.1. Mass and first moment in a stationary chart *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring.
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
From Allard Require Import AllardCompactnessStatement.
From Federer Require Import RadonBorelRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitScalarWeight.
Variables (R : realType) (X Y : metricType R).
Local Notation line := (real_line_metric R).
Local Notation emb := (ComplexScalars.embed R).

(** Source for [aer_fit_scalar_weight]: blueprint eq:ce:moment.
    Compose the real test with the projection before
    multiplying by the normalising factor. *)
Lemma aer_fit_scalar_weight (f : Y -> R) (h : X -> Y) (a : R) :
  continuous (f : Y -> line) -> continuous h ->
  @aer_fit_complex_field R X (fun x => emb (a*f (h x))).
Proof.
move=> cf ch; apply: aer_fit_field_scalar=> x.
have ck : {for x, continuous ((fun _ => a) : X -> line)} by exact: cvg_cst.
exact (@continuousM R X (fun _ => a) (f \o h) x ck (continuous_comp (ch x) (cf _))).
Qed.
End FitScalarWeight.

Section FitBundleData.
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
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation re := (@ComplexScalars.re R).
Local Notation lift := (map_mx emb).
Local Notation V := (@aer_fit_function R m).
Local Notation system := (@aer_fit_system R m 'I_l).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation grad := (@aer_fit_slope R m l).
Local Notation hess := (@aer_fit_hessian R m l).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation vec := (@aer_fit_vector R m l).
Local Notation equation := (@aer_fit_nonlinear R m l).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation evS := (@aer_fit_slope_matrix R m l).
Local Notation evD := (@aer_fit_hessian_matrix R m l).


Local Notation chart := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).
Local Notation proj := (@aer_fit_projected_matrix R m l T p q frame).
Local Notation coeff := ({ffun 'I_m -> int} -> C).
Variables (t : int) (f : 'I_l -> coeff) (a : R) (Y : 'I_m -> 'I_m -> coeff).
Hypotheses (high : 3 <= t) (fc : system (t+2) f a) (rf : real f)
  (metric : aer_fit_metric t (grad f) Y a).
Variables (F : E m -> H) (M : E m -> J).
Local Notation pair x := (F x,M x).
Hypothesis fields : exists D0, chart setT (vec f) F M D0.
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Local Notation L0 := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L0 -> GB).
Local Notation pos := (fun z : L0 => pt (inc z)).
Local Notation P0 z := (set_val (inc z).2 : Hom (E n) (E n)).
Local Notation u d := (j (e m d)).
Variables (a0 : E n) (y : E m) (b : E l) (s : R).
Local Notation h := (fun z : L0 => (s^-1 *: (p (pos z-a0)-y) : X m)).
Local Notation delta := (@aer_fit_displacement R n m p a0 y s l q b (vec f)).
Local Notation row := (@aer_fit_normal_row R n m p a0 y s l q F).
Local Notation v := (fun r (z : L0) => emb (delta (pos z) r)).
Local Notation H0 := (fun i j (z : L0) => emb (p (P0 z (u j)) i)).
Local Notation B0 := (fun r j (z : L0) => emb (q (P0 z (u j)) r)).
Local Notation S0 := (fun r j (z : L0) => emb (row (pos z) (P0 z (u j)) r)).
Local Notation Adm := (@aer_fit_admits R m).
Local Notation Q0 := ((m+2)%:Z).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation Z := (@aer_fit_graph_flux R m l f Y).
Local Notation norm := (@complex_modulus R).
Local Notation gap x := (inner_norm (@euclidean_hom_inner_productP R n n)
  (P0 x-Q (pair (h x)))).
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
Variables (mass scale amp cap K0 : R) (chi c : E m -> R) (dc : E m -> Hom (E m) R^o).
Local Notation w := (fun x : L0 => emb (scale*c (h x))).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation U1 := (@norm_class R (E m) R^o (N m) abs (GN m) GA setT).
Local Notation du := (@has_norm_differential R (E m) R^o (N m) abs setT).
Hypotheses (cc : U1 c 1%N) (dcut : forall t, du c t (dc t))
  (off : forall x, measure_support mu x -> D x -> ~ K x ->
    c (arg x) = 0 /\ dc (arg x) = 0)
  (total : bundle setT = mass%:E) (mp : 0 <= mass)
  (cp : 0 <= scale) (bound : scale*mass <= cap)
  (kp : 0 <= K0) (amp0 : 0 < amp)
  (high0 : Q0+1+1 <= t) (ap : 0 <= a)
  (positive : forall x, carrier x -> 0 <= chi (h x) <= 1)
  (square : forall x, carrier x -> c (h x) = (chi (h x))^+2)
  (height : forall x, carrier x -> N l (delta (pos x)) <= amp)
  (cutoff : forall x, carrier x -> forall u0,
    `|dc (h x) u0| <= 2*chi (h x)*K0*N m u0)
  (minimal0 : forall x, carrier x -> forall r, V (equation f Y r) (h x) = 0).
Local Notation action := (@aer_fit_measure_action R L0 bundle).
Local Notation integrated := (@aer_fit_integrated R m L0 action h).
Local Notation mult := (1+m%:R*a).
Local Notation curv := (m%:R*(m%:R*(a*n%:R))).
Local Notation energy := (@aer_fit_energy_price R l K0 (m%:R*(m%:R*a))).
Local Notation price := (@aer_fit_field_price R m mult curv energy cap).
Variables (z : coeff) (B1 : R).
Hypotheses (zc : @aer_fit_wiener R m (Q0+1+1) z B1)
  (small : forall x, measure_support mu x -> D x -> ~ K x ->
    V z (arg x) = 0 /\ forall b0, V (d b0 z) (arg x) = 0)
  (plateau : forall x, w x != emb scale ->
    V z (h x) = 0 /\ forall b0, V (d b0 z) (h x) = 0).


(** Source for [aer_fit_bundle_weight]: blueprint eq:ce:moment.
    The weight is continuous on the whole bundle. *)
Lemma aer_fit_bundle_weight : @aer_fit_complex_field R L0 w.
Proof.
have cf x := @aer_scalar_continuous_at R m setT c x (norm_class_continuous cc) I.
exact (@aer_fit_scalar_weight R L0 (X m) c h scale cf
  (@aer_fit_bundle_base R m l U p a0 y s)).
Qed.

(** Source for [aer_fit_bundle_data]: blueprint eq:ce:moment.
    The projected mass and the first moment are computed
    with one weight and one restriction of the varifold.
    Their estimates follow from stationarity in the open
    neighbourhood of the smaller test. *)
Theorem aer_fit_bundle_data :
  exists data, [ /\ integrated w (aer_fit_field_mass data),
    (forall r, integrated (fun x => w x*v r x) (aer_fit_field_height data r)) &
    @aer_fit_projected_data R m l data Z (grad f) Y z amp price ].
Proof.
have cut0 := @allard_local_compact_preimage R n m U D cd gu.
have mg := @radon_compact_measurable R L0 varifold var.1 var.2 cut cut0.
have hm := measure_restrict_is_measure var.1 cut.
have hr := radon_measure_compact_restriction var.1 var.2 cut0.
have carried : bundle (~` cut) = 0%E.
  have nil : cut `&` (~` cut) = set0.
    by apply/seteqP; split=> x // [in0 no]; exact (no in0).
  by rewrite /measure_restrict nil (measure_empty var.1).
have [all3 _] := @aer_fit_graph_fields R m l t f a high fc.
have cf := norm_class_lower (leq_trans (leqnSn 1) (leqnSn 2)) all3.
have [D1 [all2 _ df0 dF0 _]] := fields.
have cF := norm_class_lower (leqnSn 1) all2.
have df x := df0 x I.
have dF x := dF0 x I.
have [data integ] := @aer_fit_bundle_fields R m l U p q a0 y b s (vec f) F cf
  (norm_class_continuous cF) bundle w mass cut hm hr total cut0 carried
  aer_fit_bundle_weight.
exists data; split.
- exact (aer_fit_mass_integrated integ).
- exact (aer_fit_height_integrated integ).
have [hor ver] := @aer_fit_bundle_flux R m l U p q a0 y b s (vec f) F
  varifold O D K ou var stationary ow wg gu mg ck kw sp z B1 zc small
  (emb scale) w plateau data integ.
have moment := @aer_fit_bundle_moment R m l U p q a0 y b s (vec f) F
  varifold O D K ou var stationary ow wg gu mg ck kw sp z B1 zc small
  (emb scale) w plateau data integ cf df.
have minimal1 x (cx : carrier x) r := @aer_fit_graph_hessian_trace R m l T p q
  frame t f a Y high fc rf metric F M fields (h x) r (@minimal0 x cx r).
have bd x (_ : carrier x) := @aer_fit_graph_hessian_bound R m l T p q frame
  t f a Y high fc rf metric F M fields (h x).
have [e1 e2] := @aer_fit_energy_carrier R m l U varifold O D K ou var stationary
  ow wg gu mg ck kw p a0 y s sp q b (vec f) F M T frame c dc cc dcut off cf df cF dF
  mass amp K0 a chi total amp0 kp positive square height cutoff minimal1 bd.
have full := @aer_fit_support_carrier R m l U varifold D var.
have wc x (cx : carrier x) : norm (w x) = scale*(chi (h x))^+2.
  by rewrite complex_modulus_real (@square x cx) ger0_norm // mulr_ge0 // sqr_ge0.
have cut1 : Adm (Q0+1) z.
  have le : Q0+1 <= Q0+1+1 by rewrite lerDl ler01.
  exists B1; exact (aer_fit_wiener_order le (le_refl _) zc).
exact (@aer_fit_bundle_projected R m l T p q frame t f a Y high fc rf metric F M fields
  U a0 y b s bundle carrier mass scale amp cap energy chi w data integ
  high0 ap cp positive wc z hm total full mp (ltW amp0) bound cut1 height minimal0
  e1 e2 hor ver moment).
Qed.
End FitBundleData.
