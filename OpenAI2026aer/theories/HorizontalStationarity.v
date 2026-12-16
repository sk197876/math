(** OpenAI (2026), Lemma 2.10. Apply stationarity to a horizontal
    field multiplied by a scalar function of the scaled height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace
  OrthonormalFamilies FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral CompactSupportFunctionUP
  RealMetricBackground NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  InnerNormedTopology MeasureSupport SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition AllardFiniteTangentProjector
  AllardFiniteSecondFundamentalForm AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardProjectionContinuity
  AllardImageVarifoldMaps.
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
  WeightedLift ShapeBound TubeStationarity HeightVectorBounds LiftOffset
  HeightGauge HeightFlux DivergenceOffset HorizontalComponents
  HorizontalRemainder.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

From Federer Require Import ProductInnerDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HorizontalStationarity.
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
Variables (a : T -> T) (Da : T -> Hom T T).
Hypotheses (da : is_norm_class_one_field NT NT setT a Da)
  (oa : forall y, ~ K y -> a y = 0).
Local Notation H0 := (@aer_horizontal_test R n m S).
Local Notation test := (@aer_tilt_test R n m S).
Local Notation size y := (NT (a y) + OT (Da y)).
Local Notation offset y := (6*d*size y).
Local Notation block y := (aer_horizontal_transport (E y) (F y) (Da y)).
Local Notation mass y := (tr (Da y)).
Local Notation stress y Q D :=
  (IP (aer_tilt_operator Q D) (block y)).
Variables (g : V -> V) (D : V -> H).
Hypothesis components : aer_horizontal_components S A K psi M E F l d a Da g D.
Local Notation field := (aer_components_regular components).
Local Notation off := (aer_components_off components).
Local Notation tang := (aer_components_tangent components).
Local Notation lift := (@aer_lift R n S Xi g).
Variable Y1 : V -> H.
Hypothesis dy : is_norm_class_one_field N N U lift Y1.
Hypothesis mn : (m <= n)%N.
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation gap := (fun z : L => N (pos z - base z)).
Local Notation horizontal := (fun z : L => IP (D (base z)) (tau (base z)) -
  test D (base z) (plane z)).
Local Notation actual := (fun z : L => IP (Y1 (pos z)) (P (plane z))).
Local Notation scaled := (aer_scaled_density tube Xi g D D0 curved l).
Local Notation c := (@aer_variation_constant R m k).
Local Notation err := (fun z : L => if curved then c * (l+gap z) * scaled z else 0).
Local Notation point := (fun z : L => phi (base z)).
Local Notation Q0 z := (aer_tangent_plane surface (into z)).
Local Notation target z := (mass (point z) - stress (point z) (Q0 z) (plane z)).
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
Local Notation kc := (if curved then k else 0).
Local Notation mixed z a := (Z (base z) (Q z (E (point z) a))).
Variable Y0 : V -> ZH.
Hypothesis rule : forall q, U q -> patch (p q) -> forall v,
  Y0 q (l *: v) = DZ (p q) (P0 q v) (disp q) + Z (p q) v.
Hypothesis dy0 : is_norm_class_one_field N NZ U zeta Y0.
Local Notation abs := (fun u : R^o => `|u|).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (f : Z0 -> R) (Df : Z0 -> Hom Z0 R^o).
Hypothesis df : is_norm_class_one_field NZ abs setT f Df.
Local Notation val z := (zeta (pos z)).
Local Notation gradient z := (Df (val z)).
Local Notation flux z := (Y0 (pos z) (Q z (lift (pos z)))).
Local Notation int a b := (is_measure_integral V0 (real_total_integrand a) b%:E).

(** Source for [aer_horizontal_height_stationarity]: blueprint
    eq:lt:height-horizontal. The support restriction concerns
    only the base of the tube. *)
Lemma aer_horizontal_height_stationarity :
  int (fun z : L => f (val z)*actual z + gradient z (flux z)) 0.
Proof.
destruct setting as [_ [_ [_ [_ [_ [integral [st [proper _]]]]]]]].
have [cp ps] := aer_gaussian_patch geo.
have cz := (@norm_class_firstP R V Z0 N NZ GN GZ U zeta).2 (ex_intro _ _ dy0).
have cf := (@norm_class_firstP R Z0 R^o NZ abs GZ GA setT f).2 (ex_intro _ _ df).
have cw := @norm_class_compose_on R V Z0 R^o N NZ abs GN GZ GA U setT zeta f
  1 (fun _ _ => I) cz cf.
have [Dw dw] := (@norm_class_firstP R V R^o N abs GN GA U _).1 cw.
have outside q (uq : U q) (out : ~ patch (p q)) : f (zeta q) *: lift q = 0.
  by rewrite (aer_weighted_lift_off tube Xi off uq out) scaler0.
have zero := aer_weighted_tube_stationarity (aer_tube_open tube) integral.1 st proper
  (aer_nearest_class_one tube).1 cp ps dw dy outside.
suff eqn : forall z : L, Dw (pos z) (Q z (lift (pos z))) = gradient z (flux z).
  move: zero; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite eqn.
move=> z.
have uq : U (pos z) := set_valP z.
have comp := @norm_differential_compose_on R V Z0 R^o N NZ abs GN GZ GA U setT zeta f
  (pos z) _ _ (fun _ _ => I) (norm_class_one_differential dy0 uq)
  (norm_class_one_differential df I).
by rewrite (norm_differential_unique GN GA (norm_class_one_differential dw uq) comp) hom_compE.
Qed.
(** Source for [aer_horizontal_test_outside]: blueprint
    eq:lt:height-horizontal. The two summands of the trace are
    separately zero when the base lies outside the patch. *)
Lemma aer_horizontal_test_outside (z : L) :
  ~ patch (base z) -> actual z = 0 /\ flux z = 0.
Proof.
move=> out; split.
- exact (aer_horizontal_trace_off geo tube setting components dy mn out).
by rewrite (aer_weighted_lift_off tube Xi off (set_valP z) out) !(lin0 (hom_linear _)).
Qed.

(** Source for [aer_horizontal_test_inside]: blueprint
    eq:lt:horizontal-height-error. Recover the coordinate vector
    of the lifted field at a point in the patch. *)
Lemma aer_horizontal_test_inside (z : L) :
  patch (base z) -> g (base z) = M (point z) (a (point z)).
Proof.
move=> [y ky eqn].
have inv : point z = y by rewrite -eqn (norm_coordinate_cancel chart (ka ky)).
by rewrite inv -eqn (aer_components_values components (ka ky)).
Qed.
End HorizontalStationarity.
