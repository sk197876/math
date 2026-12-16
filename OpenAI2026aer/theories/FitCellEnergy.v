(** OpenAI (2026), Lemma 7.1. Mass and projected estimates on the actual fitting cylinder *)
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
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
From OpenAI2026aer Require Import FitJointEnergy FitCellGeometry FitCellHeight FitCylinder
  FitCylinderMass FitCellScale FitPriorDerivative FitPriorLipschitz GluedJet GluedInitial
  InitialCylinder FailureWindow.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellEnergy.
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
Variables (t : int) (f : 'I_l -> coeff) (Y : 'I_m -> 'I_m -> coeff).
Hypotheses (high : 3 <= t) (fc : system (t+2) f 1) (rf : real f)
  (metric : aer_fit_metric t (grad f) Y 1).

Variables (a0 : E n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L0 := (@metric_subset R GB (pt @^-1` U)).
Local Notation pos := (fun z : L0 => pt (set_val z)).
Variable varifold : set L0 -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U varifold).
Local Notation horizontal := (fun z : X n => (p (z-a0) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a0) : X l)).
Local Notation var0 := (@allard_local_total_first_variation R n m U varifold U = 0%E).
Variables (Q1 : nat) (M0 r s ell T0 : R) (y : E m).
Local Notation start := (@aer_glued_cylinder R m l U varifold a0 Q1 p q M0 r).
Local Notation cyl := (@aer_cylinder R m l a0 p q r).
Local Notation O := (@aer_failure_window R m l p q (p a0+y) (q a0) (120*ell) r).
Local Notation D := (@aer_failure_carrier R m l p q (p a0+y) (q a0) (120*ell) r).
Local Notation K := (@aer_failure_carrier R m l p q (p a0+y) (q a0) (118*ell) (r/2)).
Local Notation bundle := (measure_restrict varifold (pos @^-1` D)).
Local Notation support x := (measure_support mu x /\ D x).
Local Notation carrier := [set x : L0 | support (pos x)].
Local Notation unit := (T0*ell).
Local Notation rho := (T0^-1).
Local Notation coord b x := (b^-1 *: (horizontal x-y)).
Local Notation h := (fun x : L0 => (coord unit (pos x) : X m)).
Local Notation h2 x := (coord (ell/2) x).
Local Notation scale := ((unit^+m)^-1).
Hypotheses (ep : 0 < ell) (es : ell <= s) (rs : r = 512*s) (ys : N m y <= s)
  (dp : 0 < T0) (large : 1 <= T0) (ou : open U)
  (var : allard_local_varifold varifold) (stationary : var0) (initial : start).
Variables (K0 : R) (chi c : E m -> R) (dc : E m -> Hom (E m) R^o).
Variables (n0 : nat) (cuts : nat -> coeff) (bump : coeff) (B : R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation z := (cuts 112%N).
Local Notation Q0 := ((m+2)%:Z).
Hypotheses (room : 128*rho < pi)
  (family : @aer_fit_cutoffs R m n0 rho cuts bump B)
  (wt : @aer_fit_ring_test R m rho chi c dc K0)
  (high0 : Q0+1+1 <= t) (under : t <= n0%:Z) (mp0 : (0 < m)%N).
Variables (f0 : E m -> E l) (k : nat) (C0 amp box : R).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation ob := (@metric_open_ball R (X m)).
Hypotheses (k3 : (3 <= k)%N) (cn : 0 <= C0) (small : C0 <= 1)
  (prior : jet setT f0 k s (C0*s)) (amp0 : 0 < amp) (low : amp*unit <= ell)
  (wide : 128*rho < box)
  (repr : forall z0, N m z0 <= box -> f0 (y+unit *: z0) = f0 y+unit *: (vec f z0 : E l))
  (old : minimal (ob 0 (128*rho)) (vec f))
  (height : forall x, support x -> N l (vertical x-f0 (horizontal x)) <= amp*unit).
Local Notation action := (@aer_fit_measure_action R L0 bundle).
Local Notation integrated := (@aer_fit_integrated R m L0 action h).
Local Notation w := (fun x : L0 => emb (scale*c (h x))).
Local Notation delta := (@aer_fit_displacement R n m p a0 y unit l q (f0 y) (vec f)).
Local Notation v := (fun i0 (x : L0) => emb (delta (pos x) i0)).
Local Notation Z := (@aer_fit_graph_flux R m l f Y).
Local Notation theta := (C0*(120*ell/s)).
Local Notation energy := (@aer_fit_energy_price R l K0 (m%:R*(m%:R*1))).
Local Notation cap := (@aer_fit_mass_budget R m Q1).
Local Notation data_price := (@aer_fit_field_price R m (1+m%:R*1)
  (m%:R*(m%:R*(1*n%:R))) energy cap).
Local Notation price mass := (m%:R*(1+74)*(theta*mass+(1+1)*((energy+1)*amp*mass))).
Local Notation int f a := (is_measure_integral bundle (real_total_integrand f) a%:E).
Local Notation half := (1/2:R).


(** Source for [aer_fit_cell_scaled_mass]: blueprint ce:fit.
    The period length dominates the current radius.
    Hence the normalised mass has the same upper bound. *)
Lemma aer_fit_cell_scaled_mass mass :
  0 <= mass <= cap*ell^+m -> 0 <= scale /\ scale*mass <= cap.
Proof.
move=> /andP[mp bound].
have pos := exprn_gt0 m (mulr_gt0 dp ep).
have cp : 0 <= scale by rewrite invr_ge0 ltW.
have le : ell <= unit by rewrite -[leLHS]mul1r ler_pM2r.
have power := lerXn2r m (ltW ep) (ltW (mulr_gt0 dp ep)) le.
split=> //; rewrite mulrC ler_pdivrMr //.
exact (le_trans bound (ler_wpM2l (ltW (@aer_fit_mass_budget_positive R m Q1)) power)).
Qed.

(** Source for [aer_fit_cell_energy]: blueprint ce:fit and eq:ce:moment.
    The accepted height on the preceding ball controls
    the displacement on the present window. The physical
    graph gives a fixed tangent lift at its centre. *)
Theorem aer_fit_cell_energy :
  exists mass, [ /\ bundle setT = mass%:E,
    0 <= mass <= cap*ell^+m,
    (forall u1 : E m -> R, @aer_fit_test R m 1%N u1 ->
      exists I0 I1, [ /\ int (fun x => u1 (half*:h2 (pos x))) I0,
        int (fun x => u1 (h2 (pos x))) I1 & `|I1-half^+m*I0| <= price mass ]) &
    exists data, [ /\ integrated w (aer_fit_field_mass data),
      (forall r0, integrated (fun x => w x*v r0 x) (aer_fit_field_height data r0)) &
      @aer_fit_projected_data R m l data Z (grad f) Y z amp data_price ] ].
Proof.
have sp := lt_le_trans ep es.
have up := mulr_gt0 dp ep.
have rp : 0 < rho by rewrite invr_gt0.
have loc := @aer_fit_cell_location R m l p q a0 r ell T0 y ep dp.
have size x (sx : support x) := (loc x sx.2).1.
have [mass [total mb]] := @aer_fit_cell_mass R m l T p q frame a0 U varifold Q1
  M0 r s ell y D f0 k C0 amp T0 ep es rs ys k3 cn small prior low size height var initial.
have [cp bound] := aer_fit_cell_scaled_mass mb.
have [ow wg cd ck kw] := @aer_fit_cylinder_domain R m l T p q a0 frame r s ell y ep es rs.
have [_ gu _ _ _] := @aer_fit_cell_domain R m l T p q frame a0 U varifold Q1 M0 r s ell
  y ep es rs ys var initial.
have margin := @aer_fit_cell_annulus R m l p q a0 U varifold Q1 M0 r s ell T0 y
  ep es rs ys dp initial.
have off x sx dx kx := (margin x sx dx kx).2.
have outside x sx dx kx := (margin x sx dx kx).1.
have [_ [F [M [D0 fields]]]] := @aer_fit_graph_fields R m l t f 1 high fc.
have [F0 [df0 bd0 lip0]] := @aer_fit_prior_lipschitz R m l f0 k C0 s k3 cn sp prior.
have [_ _ df _ _] := fields.
have slope x (cx : carrier x) (hx : N m (h2 (pos x)) <= 148) :
    chi (h x) = 1 /\ forall d0, N l (F (h x) (e m d0)) <= 1 /\
      N l (F0 y (e m d0)-F (h x) (e m d0)) <= theta.
  have [le near] := loc (pos x) cx.2; split.
  - rewrite (@aer_fit_cell_next R m ell y ep (horizontal (pos x))) in hx.
    apply: (@aer_fit_cell_plateau R m T0 ell y dp ep chi c dc K0 wt
      (horizontal (pos x)) _).1.
    apply: le_trans hx _; by rewrite ler_pM2r // ler_nat.
  exact (@aer_fit_prior_slope R m l f0 (vec f) F0 F y unit box up df0
    (fun z0 => df z0 I) repr C0 s ell cn sp small bd0
    (fun x0 y0 => (lip0 x0 y0).2) (horizontal (pos x)) (lt_trans near wide) le).
have minimal0 x (cx : carrier x) r0 : V (equation f Y r0) (h x) = 0.
  apply: (@aer_fit_graph_trace_zero R m l T p q frame (ob 0 (128*rho)) t f 1 Y
    high fc rf metric old r0 (h x)).
  rewrite /metric_open_ball /mkset (metric_sym (0:X m)) inner_metric_distanceE subr0.
  exact (loc (pos x) cx.2).2.
have control x (cx : carrier x) :=
  @aer_fit_cell_height R m l p q a0 U varifold ell y D f0 amp T0 ep dp size height
    (vec f) box wide repr (pos x) cx.
have tp : 0 <= theta by rewrite mulr_ge0 // divr_ge0 ?mulr_ge0 ?ler0n ?ltW.
have step0 : 0 < ell/2 by rewrite divr_gt0.
have [transport data] := @aer_fit_joint_energy R m l T p q frame t f 1 Y high fc rf
  metric F M (ex_intro _ D0 fields) U a0 y (f0 y) unit varifold O D K ou var
  stationary ow wg gu cd ck kw up mass scale amp cap K0 chi c dc rho n0 cuts bump B
  rp room family wt off total (andP mb).1 cp bound amp0 high0 under ler01 control
  minimal0 (ell/2) theta 1 (F0 y) mp0 step0 tp ler01 slope outside.
by exists mass; split.
Qed.
End FitCellEnergy.
