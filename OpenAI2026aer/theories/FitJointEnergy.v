(** OpenAI (2026), Lemma 7.1. Mass transport and first moments with one energy estimate *)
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
From OpenAI2026aer Require Import FitPatchData FitMassCylinder.
From Allard Require Import AllardCompactnessStatement.
From Federer Require Import RadonBorelRegularity.
From Federer Require Import CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitBundleData FitMassEnergy FitRingSquare FitRingSites
  FitCutoffs FitConcentric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitJointEnergy.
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

Variables (rho : R) (n0 : nat) (cuts : nat -> coeff) (bump : coeff) (B : R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation z := (cuts 112%N).
Hypotheses (rp : 0 < rho) (room : 128*rho < pi)
  (family : @aer_fit_cutoffs R m n0 rho cuts bump B)
  (wt : @aer_fit_ring_test R m rho chi c dc K0)
  (off : forall x, measure_support mu x -> D x -> ~ K x ->
    116*rho <= N m (arg x) <= 120*rho)
  (total : bundle setT = mass%:E) (mp : 0 <= mass)
  (cp : 0 <= scale) (bound : scale*mass <= cap)
  (amp0 : 0 < amp)
  (high0 : Q0+1+1 <= t) (under : t <= n0%:Z) (ap : 0 <= a)
  (height : forall x, carrier x -> N l (delta (pos x)) <= amp)
  (minimal0 : forall x, carrier x -> forall r, V (equation f Y r) (h x) = 0).
Local Notation action := (@aer_fit_measure_action R L0 bundle).
Local Notation integrated := (@aer_fit_integrated R m L0 action h).
Local Notation mult := (1+m%:R*a).
Local Notation curv := (m%:R*(m%:R*(a*n%:R))).
Variables (step theta A : R) (F0 : H).
Local Notation energy := (@aer_fit_energy_price R l K0 (m%:R*(m%:R*a))).
Local Notation cost := ((energy+1)*amp*mass).
Local Notation h2 := (fun z : E n => step^-1 *: (p (z-a0)-y)).
Local Notation int f a := (is_measure_integral bundle (real_total_integrand f) a%:E).
Local Notation half := (1/2:R).
Local Notation price := (m%:R*(1+74)*(theta*mass+(1+A)*cost)).
Hypotheses (mp0 : (0 < m)%N) (step0 : 0 < step) (tp : 0 <= theta) (ap0 : 0 <= A)
  (slope : forall x, carrier x -> N m (h2 (pos x)) <= 148 ->
    chi (h x) = 1 /\ forall d0, N l (F (h x) (e m d0)) <= A /\
      N l (F0 (e m d0)-F (h x) (e m d0)) <= theta)
  (outside : forall x, measure_support mu x -> D x -> ~ K x -> 148 < N m (h2 x)).

Local Notation data_price := (@aer_fit_field_price R m mult curv energy cap).


(** Source for [aer_fit_joint_energy]: blueprint ce:fit and eq:ce:moment.
    The mass comparison and the first moment use the
    same Caccioppoli estimate. The two sets of tests
    vanish in the same outer annulus. *)
Theorem aer_fit_joint_energy :
  (forall u1 : E m -> R, @aer_fit_test R m 1%N u1 ->
    exists I0 I1, [ /\ int (fun x => u1 (half*:h2 (pos x))) I0,
      int (fun x => u1 (h2 (pos x))) I1 & `|I1-half^+m*I0| <= price ]) /\
  exists data, [ /\ integrated w (aer_fit_field_mass data),
    (forall r, integrated (fun x => w x*v r x) (aer_fit_field_height data r)) &
    @aer_fit_projected_data R m l data Z (grad f) Y z amp data_price ].
Proof.
have one : 1 <= n0%:Z.
  apply: le_trans _ (le_trans high under); by [].
have vanish x (sx : measure_support mu x) (dx : D x) (kx : ~ K x) :=
  @aer_fit_ring_outside R m n0 rho rp cuts bump B family chi c dc K0 wt room one
    (arg x) (@off x sx dx kx).
have nil x sx dx kx := (vanish x sx dx kx).1.
have cut0 x sx dx kx := (vanish x sx dx kx).2.
have ck0 := aer_fit_ring_class wt.
have dk0 := aer_fit_ring_derivative wt.
have kp := aer_fit_ring_constant wt.
have positive x (_ : carrier x) := aer_fit_ring_range wt (h x).
have square x (_ : carrier x) := aer_fit_ring_square wt (h x).
have cutoff x (_ : carrier x) := aer_fit_ring_price wt (h x).
split.
- exact (@aer_fit_mass_energy R m l T p q frame t f a Y high fc rf metric F M fields
    U a0 y b s varifold O D K ou var stationary ow wg gu cd ck kw sp
    mass amp K0 chi c dc ck0 dk0 nil total mp kp amp0 positive square height cutoff
    minimal0 step theta A F0 mp0 step0 tp ap0 slope outside).
have band := @aer_fit_cutoff_band R m n0 rho cuts bump B family 112%N isT.
have zc := aer_fit_wiener_order (le_trans high0 under) (le_refl _) (aer_fit_band_bound band).
have plateau x := @aer_fit_ring_plateau R m n0 rho rp cuts bump B family chi c dc K0
  wt room one scale (h x).
exact (@aer_fit_bundle_data R m l T p q frame t f a Y high fc rf metric F M fields
  U a0 y b s varifold O D K ou var stationary ow wg gu cd ck kw sp mass scale amp
  cap K0 chi c dc ck0 dk0 nil total mp cp bound kp amp0 high0 ap positive square
  height cutoff minimal0 z B zc cut0 plateau).
Qed.
End FitJointEnergy.
