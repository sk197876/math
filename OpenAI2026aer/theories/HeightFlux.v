(** OpenAI (2026), Lemma 2.10. The mixed term in the derivative
    of a scalar height function multiplying a horizontal test. *)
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
  HeightGauge.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HeightFlux.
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
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation kc := (if curved then k else 0).
Local Notation point := (fun z : L => phi (base z)).
Local Notation mixed z a := (Z (base z) (Q z (E (point z) a))).
Variable Y0 : V -> ZH.
Hypothesis rule : forall q, U q -> patch (p q) -> forall v,
  Y0 q (l *: v) = DZ (p q) (P0 q v) (disp q) + Z (p q) v.
Variable g : V -> V.
Hypothesis tang : forall z, S z -> Tan z (g z).
Local Notation lift := (@aer_lift R n S Xi g).
Local Notation b z := (l^-1 *: lift (pos z)).

(** Source for [aer_tangent_height_projection]: blueprint
    eq:lt:horizontal-height-error. The normal coordinate of the
    projection of a tangent vector costs the square root of the tilt. *)
Lemma aer_tangent_height_projection (z : L) (v : V) :
  patch (base z) -> tau (base z) v = v ->
  NZ (Z (base z) (Q z v)) <= Num.sqrt (tilt z)*N v.
Proof.
move=> pz fixed.
have [_ [_ [_ [_ [_ [_ [_ [_ dp]]]]]]]] := setting.
have frame := aer_height_frame_bounds gauge.
have high := aer_height_normal_response tube dp frame pz fixed.
have tang0 := aer_nearest_tangent tube (norm_class_one_differential dp (set_valP z)) (Q z v).
by rewrite (linB (hom_linear (Z (base z)))) (aer_frame_normal frame pz tang0) subr0 in high.
Qed.

(** Source for [aer_horizontal_height_flux]: blueprint
    eq:lt:horizontal-height-error. The two summands come from
    the normal connection and the horizontal lift, respectively. *)
Theorem aer_horizontal_height_flux (z : L) (a : T) :
  patch (base z) -> g (base z) = M (point z) a ->
  NZ (Y0 (pos z) (Q z (lift (pos z))) - mixed z a) <=
    (8*C0 * l*Num.sqrt (ref z)+(d+2*kc*N (z0 z))*Num.sqrt (tilt z))*NT a.
Proof.
move=> pz rep.
have [_ [tensor _]] := setting.
have uq : U (pos z) := set_valP z.
have lp := aer_gaussian_scale geo.
have ky : K (point z).
  have [y ky eqn] := pz.
  by rewrite -eqn (norm_coordinate_cancel chart (ka ky)).
have at0 : psi (point z) = base z.
  have [y ky' eqn] := pz.
  by rewrite -eqn (norm_coordinate_cancel chart (ka ky')).
have qp : set_val (aer_tangent_plane surface (into z)) = tau (psi (point z)).
  by rewrite at0 aer_tangent_planeE.
have frame := aer_gaussian_frame geo ky qp.
have [length err] := aer_horizontal_offset geo tube setting uq ky rep.
have fixed : tau (base z) (b z - E (point z) a) = b z - E (point z) a.
  rewrite (linB (hom_linear _)) (linZ (hom_linear _)) (aer_lift_tangent tube tensor tang uq).
  by rewrite (aer_horizontal_fixed frame).
have high := aer_tangent_height_projection pz fixed.
rewrite (linB (hom_linear (Q z))) (linB (hom_linear (Z (base z)))) in high.
have eqn : Q z (lift (pos z)) = l *: Q z (b z).
  by rewrite (linZ (hom_linear (Q z))) scalerA mulfV ?(gt_eqF lp) // scale1r.
rewrite eqn (@rule _ uq pz) -addrA.
apply: (le_trans (inner_norm_triangle hZ _ _)).
have le := aer_gauge_weight geo tube setting gauge (Q z (b z)) pz.
apply: (le_trans (lerD le high)).
have nn := aer_height_connection_bound gauge.
have coeff := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) nn) (ltW lp)) (sqrtr_ge0 (ref z)).
have blo := le_trans (aer_projected_length (plane z) (b z)) length.
apply: (le_trans (lerD (ler_wpM2l coeff blo) (ler_wpM2l (sqrtr_ge0 (tilt z)) err))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_scalar_height_flux]: blueprint eq:lt:horizontal-height-error.
    Apply a differential at the actual scaled height. *)
Theorem aer_scalar_height_flux (z : L) (a : T) (D : Hom Z0 R^o) (b0 : R) :
  patch (base z) -> g (base z) = M (point z) a ->
  0 <= b0 -> (forall v, `|D v| <= b0*NZ v) ->
  `|D (Y0 (pos z) (Q z (lift (pos z)))) - D (mixed z a)| <=
    b0*((8*C0 * l*Num.sqrt (ref z)+(d+2*kc*N (z0 z))*Num.sqrt (tilt z))*NT a).
Proof.
move=> pz rep bn le.
rewrite -(linB (hom_linear D)).
exact (le_trans (le _) (ler_wpM2l bn (@aer_horizontal_height_flux z a pz rep))).
Qed.

(** Source for [aer_flat_height_flux]: blueprint eq:lt:height-horizontal.
    The two projected vectors agree before applying a differential. *)
Lemma aer_flat_height_flux (z : L) (a : T) :
  curved = false -> d = 0 ->
  patch (base z) -> g (base z) = M (point z) a ->
  Y0 (pos z) (Q z (lift (pos z))) = mixed z a.
Proof.
move=> flat zero pz rep.
have le := @aer_horizontal_height_flux z a pz rep.
have off : ref z = 0 by rewrite /aer_tube_weight /aer_reference_weight flat.
rewrite off sqrtr0 flat zero !mulr0 !mul0r !add0r in le.
rewrite !mul0r in le.
by apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hZ) eq_le le (inner_norm_nonnegative hZ).
Qed.
(** Source for [aer_horizontal_flux_constant]: blueprint
    eq:lt:horizontal-height-error. The coefficient K0 bounds
    the deviation d divided by l. *)
Lemma aer_horizontal_flux_constant (z : L) (K0 : R) :
  0 <= K0 -> d <= K0 * l ->
  8*C0 * l*Num.sqrt (ref z)+(d+2*kc*N (z0 z))*Num.sqrt (tilt z) <=
    (8*C0+K0+2*k)*(l+N (z0 z))*(Num.sqrt (tilt z)+Num.sqrt (ref z)).
Proof.
move=> kn dl.
have pn := aer_height_connection_bound gauge.
have cn := aer_tube_curvature tube.
have ln := ltW (aer_gaussian_scale geo).
have hn := inner_norm_nonnegative hB (z0 z).
pose c := 8*C0+K0+2*k.
have vk : kc <= k by case: curved.
have le : 8*C0 * l <= c * (l+N (z0 z)).
  apply: (ler_pM (mulr_ge0 (ler0n R 8) pn) ln); rewrite /c; lra.
have hi : d+2*kc*N (z0 z) <= c * (l+N (z0 z)).
  rewrite mulrDr; apply: lerD.
  - apply: (le_trans dl); apply: (ler_wpM2r ln); rewrite /c; lra.
  apply: (ler_wpM2r hn); rewrite /c; lra.
rewrite [leRHS]mulrDr [leRHS]addrC.
exact (lerD (ler_wpM2r (sqrtr_ge0 _) le) (ler_wpM2r (sqrtr_ge0 _) hi)).
Qed.
End HeightFlux.
