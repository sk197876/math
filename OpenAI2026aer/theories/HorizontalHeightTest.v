(** OpenAI (2026), Lemma 2.10. The horizontal identity and the
    two errors in its coordinate expression. *)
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
  HorizontalRemainder HorizontalStationarity.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HorizontalHeightTest.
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
Local Notation back := (aer_chart_lift phi psi K).
Local Notation model z y :=
  (f (val z)*(mass y-stress y (Q0 z) (plane z)) +
    gradient z (Z (base z) (Q z (E y (a y))))).
Local Notation main z := (back (fun y => model z y) (base z)).
Local Notation r1 z := (actual z - target z).
Local Notation r2 z := (gradient z (flux z) - gradient z (mixed z (a (point z)))).
Local Notation e0 z := (err z + (n%:R * (2*d*NT (a (point z))) + offset (point z)*tilt z)).
Local Notation e1 z :=
  ((8*C0 * l*Num.sqrt (ref z)+(d+2*kc*gap z)*Num.sqrt (tilt z))*NT (a (point z))).

(** Source for [aer_horizontal_height_identity]: blueprint eq:lt:height-horizontal,
    eq:lt:horizontal-height-error. The error r multiplies the value
    of the height function. The error b contains its differential. *)
Definition aer_horizontal_height_identity :=
  exists r b : L -> R,
    [ /\ int (fun z => main z + (f (val z)*r z + b z)) 0,
      forall z, ~ patch (base z) -> r z = 0 /\ b z = 0,
      forall z, patch (base z) -> `|r z| <= e0 z,
      forall z, patch (base z) -> forall B0, 0 <= B0 ->
        (forall w, `|gradient z w| <= B0*NZ w) -> `|b z| <= B0*e1 z &
      curved = false -> d = 0 -> forall z, r z = 0 /\ b z = 0 ].

(** Source for [aer_horizontal_identity_proof]: blueprint lt:heighttests.
    Set both errors equal to zero outside the chart. *)
Theorem aer_horizontal_identity_proof : aer_horizontal_height_identity.
Proof.
pose r (z : L) := if asbool (patch (base z)) then r1 z else 0.
pose b (z : L) := if asbool (patch (base z)) then r2 z else 0.
have outside z (pz : ~ patch (base z)) : r z = 0 /\ b z = 0.
  by rewrite /r /b (asboolF pz).
exists r,b; split.
- have zero := aer_horizontal_height_stationarity geo tube setting components dy dy0 df.
  move: zero; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> z; case: (pselect (patch (base z)))=> pz.
  + rewrite /r /b (asboolT pz).
    rewrite (aer_chart_lift_on _ _ pz).
    have step (u x y w t : R) : u*x + y = u*w+t+(u*(x-w)+(y-t)) by ring.
    exact (step _ _ _ _ _).
  destruct (aer_horizontal_test_outside geo tube setting components dy mn Y0 pz) as [tr0 fl0].
  destruct (outside z pz) as [rr bb].
  rewrite tr0 fl0 (lin0 (hom_linear _)).
  rewrite (aer_chart_lift_off _ _ pz) rr bb.
  by rewrite !mulr0 !add0r.
- exact outside.
- move=> z pz; rewrite /r (asboolT pz).
  exact (aer_horizontal_trace_error geo tube setting components dy mn pz).
- move=> z pz B0 bn le; rewrite /b (asboolT pz).
  exact (aer_scalar_height_flux geo tube setting gauge rule tang pz
    (aer_horizontal_test_inside geo components pz) bn le).
move=> no zero z; case: (pselect (patch (base z)))=> pz; last exact (outside z pz).
rewrite /r /b (asboolT pz).
have tr0 := aer_flat_horizontal_trace geo tube setting components dy mn no zero pz.
have fl0 := aer_flat_height_flux geo tube setting gauge rule tang no zero pz
  (aer_horizontal_test_inside geo components pz).
by rewrite tr0 fl0 !subrr.
Qed.
End HorizontalHeightTest.
