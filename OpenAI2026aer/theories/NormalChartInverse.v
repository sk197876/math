(** OpenAI (2026), Lemma 2.10. The derivative of a base test
    in the direction of a projected normal vector. *)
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
  WeightedLift ShapeBound TubeStationarity HeightGauge HeightFlux HeightVectorBounds NormalFrame NormalNearest.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalChartInverse.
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

Local Notation BT := (@euclidean_inner_product R m).
Local Notation OX := (@euclidean_operator_norm R m j).
Local Notation OV := (@euclidean_operator_norm R j j).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (I0 : V -> ZV) (DI0 : V -> Hom V ZV).
Local Notation c := (if curved then C0 else 0).
Local Notation zeta := (aer_scaled_height S l Z).
Local Notation Q z := (P (plane z)).
Local Notation point := (fun z : L => phi (base z)).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation kc := (if curved then k else 0).

Hypothesis frame : aer_normal_frame S W K psi curved Z C0 I0 DI0.
Local Notation mixed z := (hom_comp (Z (base z)) (hom_comp (Q z) (E (point z)))).
Local Notation shear z := (4*d+2*kc*N (disp (pos z))).
Local Notation inv z w := (l *: C (base z) (P0 (pos z) w)).
Local Notation vertical z v := (Q z (I0 (base z) v)).

(** Source for [aer_normal_inverse_chart]: blueprint eq:lt:height-normal.
    Bound the error of the inverse chart on the tangent plane. *)
Lemma aer_normal_inverse_chart z :
  patch (base z) -> forall w, Tan (base z) w ->
  NT (l *: C (base z) w - F (point z) w) <= 2*d*N w.
Proof.
move=> pz w tw.
have ky : K (point z).
  have [y ky eqn] := pz.
  by rewrite -eqn (norm_coordinate_cancel chart (ka ky)).
have at0 : psi (point z) = base z.
  have [y ky' eqn] := pz.
  by rewrite -eqn (norm_coordinate_cancel chart (ka ky')).
have [inv0 fix0 image] := @aer_chart_tangent R m n S W A phi psi chart C M
  (aer_gaussian_inverse geo) (aer_gaussian_map geo) _ (ka ky).
rewrite at0 in fix0.
have qp : set_val (aer_tangent_plane surface (into z)) = tau (psi (point z)).
  by rewrite at0 aer_tangent_planeE.
have metric := aer_gaussian_metric geo surface ky qp.
have hor := aer_normal_horizontal_frame geo tube pz.
have fixed : tau (base z) w = w := height_projector_fixed surface (into z) tw.
have same : M (point z) (C (base z) w) = tau (base z) w by rewrite fixed (fix0 _ tw).
apply: (le_trans (aer_horizontal_chart_inverse hor metric same)).
have le := aer_horizontal_lower metric (C (base z) w).
rewrite same fixed in le.
rewrite -mulrA [2*d]mulrC -mulrA.
exact (ler_wpM2l (aer_gaussian_deviation geo) le).
Qed.

(** Source for [aer_normal_scaled_inverse]: blueprint lt:new-nearest,
    eq:lt:height-normal. The bound involves the tangential component
    of the argument of the inverse. *)
Theorem aer_normal_scaled_inverse z :
  patch (base z) -> forall w,
  NT (inv z w - F (point z) w) <= shear z * N (tau (base z) w).
Proof.
move=> pz w.
have [_ [_ [_ [_ [_ [_ [_ [_ dp]]]]]]]] := setting.
have uq : U (pos z) := set_valP z.
have tw := aer_nearest_tangent tube (norm_class_one_differential dp uq) w.
have hor := aer_normal_horizontal_frame geo tube pz.
have fixed : F (point z) (tau (base z) w) = F (point z) w.
  by rewrite -(aer_horizontal_projection hor) (aer_horizontal_inverse hor).
have [len err] := aer_normal_nearest_bounds tube setting uq w.
have le := aer_normal_inverse_chart pz tw.
have dn := aer_gaussian_deviation geo.
have near := le_trans le (ler_wpM2l (mulr_ge0 (ler0n R 2) dn) len).
have term := aer_horizontal_coordinates hor (P0 (pos z) w - tau (base z) w).
rewrite (linB (hom_linear _)) fixed in term.
rewrite -[inv z w](subrK (F (point z) (P0 (pos z) w))) -addrA.
apply: (le_trans (inner_norm_triangle hA _ _)).
apply: (le_trans (lerD near (le_trans term err))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_normal_mixed_error]: blueprint eq:lt:height-normal.
    Take the adjoint of the mixed block only after the estimate
    on the inverse chart. *)
Theorem aer_normal_mixed_error z :
  patch (base z) -> forall v a,
  `|BT a (inv z (vertical z v)) - BZ v (mixed z a)| <=
    shear z * NZ v * OX (mixed z) * NT a.
Proof.
move=> pz v a.
have kn : 0 <= kc := aer_tube_curvature (aer_effective_nearest_tube tube setting).
have sn : 0 <= shear z := addr_ge0 (mulr_ge0 (ler0n R 4) (aer_gaussian_deviation geo))
  (mulr_ge0 (mulr_ge0 (ler0n R 2) kn) (inner_norm_nonnegative hB _)).
have le := aer_normal_scaled_inverse pz (vertical z v).
have upper := le_trans le (ler_wpM2l sn (aer_normal_mixed_norm geo tube frame pz v)).
rewrite -(aer_normal_mixed_pairing geo tube frame pz) -(bilBr (inner_bilinear hA)).
apply: (le_trans (inner_cauchy hA _ _)).
rewrite [leRHS]mulrC -[shear z * _ * _]mulrA.
exact (ler_wpM2l (inner_norm_nonnegative hA a) upper).
Qed.
End NormalChartInverse.
