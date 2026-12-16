(** OpenAI (2026), Section 5.3 and Lemma 6.2.
    The mixed flux and the radial term use the same vector field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialDirectional NormClassOneUP NormRegularity
  NormRegularityOperations InnerMetric InnerNorm InnerCauchy InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerProductUP
  InnerProductLaws TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace
  OrthonormalFamilies FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral CompactSupportFunctionUP
  RealMetricBackground NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  InnerNormedTopology MeasureSupport SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps PushforwardMeasurableSets
  RealCurveDerivativeUP BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic
  RadonBorelRegularity HausdorffClosedCoverAgreement MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic BVCurveMeasurable.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition AllardFiniteTangentProjector
  AllardFiniteSecondFundamentalForm AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardProjectionContinuity
  AllardImageVarifoldMaps AllardLocalWeightRegularity.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace
  HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff GaussianHorizontal
  OperatorCalculus ChartCoordinates CoordinateGradient FieldLocalisation ShapeTrace
  VariationContinuity ParametricField TangentTensor TubeTilt MassExcess TotalVariation
  MassVariation GaussianCoordinates BundleCut ChartLocal ParametricDivergence
  GaussianProbes SignedTestError SignedChartAction NearestTube NearestDifferential
  TangentRegularity LiftField LiftNormal TensorDerivative MeanField RelativeDerivative
  LiftCurvature ShapeInverse LiftEstimate LiftPointwise CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian BorelJacobian ScaledVariation BundleIntegrals
  VariationTerms LiftStationarity VariationError FlatTube CurvedVariation
  RadialContinuity SelectionChart GaussianDivergence GaussianGeometricError
  PatchLiftContinuity ChartPullback CompactPatchTest HeightCoordinates HeightFrame
  WeightedLift ShapeBound TubeStationarity HeightVectorBounds LiftOffset HeightGauge
  HeightFlux DivergenceOffset HorizontalComponents HorizontalRemainder RealIntegrals
  IntegralCauchy GaussianBundle GaussianBundleBounds GaussianIntegralBounds
  ProjectedBorel ChartVariation GaussianBalance GaussianStationarity GaussianAction
  GaussianMeasures CompactCoordinates HeightGaussianDerivative HeightGaussianMass
  FrameContinuity HeightHessian GaussianTransition GaussianTail
  HeightGaussianFlux HeightGaussianPairing GaussianHorizontalTail CutoffGradient
  HorizontalStationarity HorizontalHeightTest HorizontalHeight NormalFrame
  NormalNearest NormalChartInverse NormalBaseTest NormalVectorField NormalVariation
  NormalFlatTest NormalCurvedTest NormalErrorFactor ExcessBlock ExcessChartBlocks
  ExcessFlux.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.



Section ExcessChartPair.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).
Hypothesis geo : aer_gaussian_chart S W A K phi psi C M E F l d.
Local Notation chart := (aer_gaussian_coordinates geo).
Local Notation ck := (aer_gaussian_compact geo).
Local Notation ka := (aer_gaussian_domain geo).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Variables (k : R) (U : set X) (tube : @aer_nearest_tube R n m S U k).
Local Notation surface := (aer_tube_manifold tube).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation plane := (fun z : L => (inc z).2).
Local Notation into := (fun z : L => @aer_tube_range R n m S U k tube (pos z) (set_valP z)).
Variables (Xi : V -> Hom V H) (D0 : V -> H) (curved : bool)
  (V0 : set L -> \bar R) (P0 : V -> H).
Hypothesis setting : aer_selection_tube k S Xi D0 curved V0 P0.
Local Notation weight := (@local_varifold_weight R n m U V0).
Local Notation nu := (measure_pushforward p weight).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation en := (fun z => tilt z + ref z).
Local Notation int a b := (is_measure_integral V0 (real_total_integrand a) b%:E).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation pull a := (fun z : L => back a (base z)).

Variable j : nat.
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NZ := (inner_norm hZ).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation ZH := (Hom V Z0).
Local Notation ZN := (@euclidean_operator_norm R n j).
Local Notation ZG := (@euclidean_operator_norm_is_norm R n j).
Local Notation ZV := (Hom Z0 V).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation Nor y := (inner_normal_cone N B S y).
Variables (W0 : set X) (Z : V -> ZH) (DZ : V -> Hom V ZH) (C0 : R).
Hypotheses (sw : S `<=` W0) (dz : is_norm_class_one_field N ZN W0 Z DZ).
Local Notation height := (aer_height_coordinates S Z).
Local Notation disp := (fun x : V => x - p x).
Hypothesis gauge : aer_height_gauge S K psi l curved Z DZ C0.
Local Notation zeta := (aer_scaled_height S l Z).
Local Notation Q z := (P (plane z)).
Local Notation z0 := (fun z : L => disp (pos z)).

Local Notation val z := (zeta (pos z)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation BT := (@euclidean_inner_product R m).
Local Notation point := (fun z : L => phi (base z)).
Local Notation Q0 z := (aer_tangent_plane surface (into z)).
Variables (x : Y) (h : R) (f eta : Y -> R) (df : T -> Hom T R^o).
Hypothesis cut : aer_chart_cutoff x K h f eta df.
Local Notation Gf s := (aer_local_gaussian x s f).
Local Notation Jf s := (aer_local_rate x s f).
Local Notation D := (@has_real_curve_derivative R).
Variables (Gamma : Z0 -> R) (DG : Z0 -> Hom Z0 R^o).
Hypothesis dG : is_norm_class_one_field NZ abs setT Gamma DG.
Variables (I0 : V -> ZV) (DI0 : V -> Hom V ZV).
Hypothesis di : is_norm_class_one_field N oz W0 I0 DI0.
Variables (grad : Z0 -> Z0) (Hess : Z0 -> Hom Z0 Z0).
Hypotheses (der : is_norm_class_one_field NZ NZ setT grad Hess)
  (rep : forall y v, DG y v = BZ (grad y) v).
Local Notation bm := (@coordinate_basisP R j).
Local Notation XZ := (inner_metric_space hZ).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB basis)).
Local Notation IZ := (inner_metric_space (hom_inner_productP hZ hB bm)).
Local Notation ZZ := (inner_metric_space (hom_inner_productP hZ hZ bm)).
Local Notation VZ := (inner_metric_space (hom_inner_productP hB hZ basis)).
Local Notation hess z :=
  (IP (hom_comp (I0 (base z)) (hom_comp (Hess (val z)) (Z (base z)))) (Q z)).
Local Notation u0 z := (Gamma (val z)).
Local Notation v0 z := (grad (val z)).
Local Notation u s := (aer_gaussian_direction x s).
Local Notation rad s z := (aer_radial_defect (plane z) (E (point z) (u s (point z)))).
Local Notation cost z := ((m%:R+tilt z) * `|u0 z| + NZ (v0 z)).
Local Notation penalty := (fun z : L => pull eta z * cost z).
Local Notation core s z := (u0 z*(rad s z-tilt z)+s^+2*hess z).
Local Notation moment s := (fun z : L => pull (Gf s) z * core s z).
Variable s : R.
Local Notation ker := (@aer_gaussian R Y x s m).
Local Notation field := (aer_cutoff_field x s f).
Hypothesis frame : aer_normal_frame S W K psi curved Z C0 I0 DI0.
Hypothesis mn : (m <= n)%N.
Local Notation area Da y := (tr (Da y)).
Local Notation stress Da z := (fun y : T => IP (aer_tilt_operator (Q0 z) (plane z))
  (aer_horizontal_transport (E y) (F y) (Da y))).
Local Notation flux z y w := (Z (base z) (Q z (E y w))).
Local Notation basegrad b := (fun y : T => ker y *: b y - (Gf s y/s) *: u s y).
Local Notation hor Da := (fun z : L => back (fun y =>
  u0 z*(area Da y - stress Da z y) + DG (val z) (flux z y (field y))) (base z)).
Local Notation ver b := (fun z : L => back (fun y =>
  Gf s y*hess z + BZ (v0 z) (flux z y (basegrad b y))) (base z)).

Local Notation mblock z := (hom_comp (Z (base z)) (hom_comp (Q z) (E (point z)))).
Local Notation OX := (@euclidean_operator_norm R m j).
Local Notation OV := (@euclidean_operator_norm R j j).
Local Notation dist z := (N (disp (pos z))).
Local Notation hm := (aer_mean_field Xi).
Local Notation G1 z := (Gf s (point z)).
Local Notation bulk z := (aer_gaussian_weight x s f (point z)).
Local Notation tail z := (aer_gaussian_weight x s eta (point z)).
Local Notation T0 z := (u s (point z)).
Local Notation gap := (fun z : L => N (pos z - base z)).
Local Notation c := (@aer_variation_constant R m k).
Local Notation H0 := (@aer_horizontal_test R n m S).
Local Notation j0 := (@aer_normal_constant R m n C0 k).
Variables (Da : T -> Hom T T) (b : T -> T) (v : Z0 -> Z0).
Hypotheses (sp : 0 < s) (s1 : s <= 1)
  (da : is_norm_class_one_field NT NT setT field Da)
  (bound : forall y, NT (b y) <= eta y)
  (twice : forall w, grad w = 2 *: v w)
  (bounds : forall w, [ /\ 0 <= Gamma w <= s^+2, NZ (grad w) <= 2,
    NZ (grad w)^+2 <= 4*Gamma w & OV (Hess w) <= 12 ]).
Local Notation vec z := (v (val z)).
Local Notation gf z := (pull (Gf s) z).
Local Notation mu z := (NZ (vec z)/s).
Local Notation mix z := (gf z*BZ (vec z) (mblock z (T0 z))/s).
Local Notation main z := (G1 z*u0 z*(rad s z-tilt z)+s^+2*G1 z*hess z).
Local Notation cp z := ((m%:R+n%:R+2)*s^+2*tail z).
Local Notation change z := (pull (Jf s) z*u0 z).

Local Lemma excess_pair_tail (r g w t : R) :
    0 <= r -> r <= n%:R -> 0 <= g <= s^+2 -> 0 <= w <= 2 -> 0 <= t ->
    ((m%:R+r)* `|g|+s^+2*w)*t <= (m%:R+n%:R+2)*s^+2*t.
Proof.
move=> rn rn0 /andP[gn gb] /andP[wn wb] tn.
rewrite (ger0_norm gn) [(_+2)*s^+2]mulrDl [2*s^+2]mulrC.
apply: (ler_wpM2r tn); apply: lerD; last exact (ler_wpM2l (sqr_ge0 _) wb).
exact (ler_pM (addr_ge0 (ler0n R m) rn) gn (lerD (lexx _) rn0) gb).
Qed.

(** Source for [aer_excess_chart_pair]: blueprint
    eq:ex:moment-derivative and eq:pk:flux-lower. The
    vertical test separates into the trace, twice the
    signed mixed flux, and a cut-off derivative term. *)
Theorem aer_excess_chart_pair z :
    patch (base z) ->
    `|change z+(hor Da z+s^+2*ver b z)-main z| <= cp z /\
    `|s^+2*ver b z-(s^+2*(G1 z*hess z)-2*s^+2*mix z)| <= cp z.
Proof.
move=> pz.
have [_ _ local0 _ _] := aer_excess_chart_blocks geo tube gauge pz.
have contraction w : NZ (mblock z w) <= NT w.
  rewrite !hom_compE.
  apply: (le_trans (aer_frame_contraction (aer_height_frame_bounds gauge) pz _)).
  apply: (le_trans (aer_projected_length (plane z) _)).
  by rewrite (aer_horizontal_length local0).
have [an v2 _ _] := bounds (val z).
have jn := aer_tube_tilt_nonnegative tube z.
have hi : tilt z <= n%:R.
  apply: (le_trans (aer_tilt_codimension (Q0 z) (plane z))).
  by rewrite lerBlDr lerDl ler0n.
have tn := @aer_gaussian_weight_nonnegative R m x s sp eta (point z)
  (aer_cutoff_positive cut _).
have len := inner_norm_nonnegative hZ (v0 z).
have le := excess_pair_tail jn hi an (introT andP (conj len v2)) tn.
split.
- rewrite !(aer_chart_lift_on _ _ pz).
  apply: (le_trans _ le).
  exact (aer_height_gaussian_pairing local0 sp s1 cut (rep (val z)) (plane z)
    (u0 z) (hess z) (norm_class_one_differential da (a:=point z) I)
    contraction (bound _)).
have cut0 := aer_height_gaussian_flux_tail sp cut (v0 z) contraction (bound (point z)).
have loss : s^+2*NZ (v0 z)*tail z <= cp z.
  apply: (le_trans _ le); apply: (ler_wpM2r tn).
  by rewrite lerDr (mulr_ge0 (addr_ge0 (ler0n R m) jn) (normr_ge0 _)).
rewrite !(aer_chart_lift_on _ _ pz).
have eqn (g0 b0 w0 u1 : R) : w0 = b0-2*u1 ->
    s^+2*(g0+w0)-(s^+2*g0-2*s^+2*u1) = s^+2*b0.
  by move=> ->; ring.
have step : BZ (v0 z) (flux z (point z) (basegrad b (point z))) =
    ker (point z)*BZ (v0 z) (mblock z (b (point z))) -
      2*(G1 z*BZ (vec z) (mblock z (T0 z))/s).
  rewrite twice.
  exact (@aer_excess_flux_split R m j s (G1 z) (ker (point z))
    (vec z) (T0 z) (b (point z)) (mblock z)).
by rewrite (eqn _ _ _ _ step) mulrA; exact (le_trans cut0 loss).
Qed.

(** Source for [aer_excess_chart_flux]: blueprint eq:ex:radial-bound
    and eq:pk:flux-lower. The inequalities include points off
    the patch where the common weight vanishes. *)
Theorem aer_excess_chart_flux z (a : R) : 0 <= a ->
    (a*mix z)^+2 <= (a*gf z*mu z^+2)*(a*gf z*(NT (T0 z)^+2*tilt z)) /\
    forall w, 4*w*s^+2*(a*mix z) <=
      s^+2*(a*gf z*rad s z)+4*w^+2*(a*gf z*u0 z).
Proof.
move=> an.
case: (pselect (patch (base z)))=> pz; last first.
  rewrite (aer_chart_lift_off _ _ pz).
  split; first by rewrite !mulr0 !mul0r !mulr0 expr0n.
  by move=> w; rewrite !mulr0 !mul0r !mulr0 add0r.
have [_ _ _ _ mixed] := aer_excess_chart_blocks geo tube gauge pz.
have [lo hi] := andP (mixed (T0 z)).
have gn : 0 <= gf z.
  rewrite (aer_chart_lift_on _ _ pz).
  exact (mulr_ge0 (andP (aer_cutoff_values cut _)).1 (ltW (aer_gaussian_positive x m sp _))).
have [_ _ len _] := bounds (val z).
have va : NZ (vec z)^+2 <= u0 z.
  by rewrite twice inner_normZ (ger0_norm (ler0n R 2)) exprMn -natrX
    (ler_pM2l (ltr0n R 4)) in len.
have eqn : a*mix z = a*gf z*BZ (vec z) (mblock z (T0 z))/s by ring.
rewrite eqn.
split.
- exact (@aer_excess_flux_square R m j s (a*gf z) (vec z) (T0 z) (mblock z)
    (tilt z) (le_trans lo hi)).
move=> w.
exact (@aer_excess_flux_radial R m j s (a*gf z) (vec z) (T0 z) (mblock z)
  (rad s z) (u0 z) w sp (mulr_ge0 an gn) lo va).
Qed.
End ExcessChartPair.
