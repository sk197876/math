(** OpenAI (2026), Lemma 2.9. The Gaussian integrals
    over the stationary varifold with plane variable retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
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
  PatchLiftContinuity ChartPullback CompactPatchTest.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianBundle.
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

(** Source for [aer_patch_bundle_weight]: blueprint lt:gaussian.
    Properness of the projection on the support gives summability
    of a compactly supported base test times a continuous weight. *)
Lemma aer_patch_bundle_weight (a : Y -> R) (b : L -> R) :
  continuous (a : Y -> line) -> (forall y, ~ K y -> a y = 0) ->
  continuous (b : L -> line) ->
  summable_real_functions V0 (fun z => pull a z * b z).
Proof.
move=> ca oa cb.
have [_ [_ [_ [_ [_ [integral [_ [proper dp]]]]]]]] := setting.
have [cp ps] := aer_gaussian_patch geo.
have cont := @aer_patch_lift_continuous R m n S W A K phi psi chart ck ka
  [the topologicalType of L] base (aer_base_continuous tube) into a ca oa.
apply: (@aer_bundle_summable R n m U S p V0 integral.1 proper patch _ cp ps).
- move=> z; change ((fun q => pull a q * b q) @ nbhs z --> (pull a z * b z : R^o)).
  by apply: cvgM; [exact (cont z) | exact (cb z)].
by move=> z nz; rewrite (aer_chart_lift_off _ _ nz) mul0r.
Qed.
(** Source for [aer_patch_bundle_error]: blueprint eq:lt:gaussian-curved.
    The second part of the error measure has density e plus the
    reference weight with respect to the varifold. *)
Lemma aer_patch_bundle_error (a : Y -> R) :
  continuous (a : Y -> line) -> (forall y, ~ K y -> a y = 0) ->
  summable_real_functions V0 (fun z => pull a z * en z).
Proof.
move=> ca oa; apply: (aer_patch_bundle_weight ca oa).
have [high [tensor [dh _]]] := setting.
move=> z; change ((fun q => tilt q + ref q) @ nbhs z --> (tilt z + ref z : R^o)).
apply: cvgD; first exact (@aer_tube_tilt_continuous R n m S U k tube z).
exact (@aer_tube_weight_continuous R n m S U k tube Xi D0 curved high tensor dh z).
Qed.

Variables (x : Y) (s : R) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W0 := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Local Notation radial :=
  (fun z : L => aer_radial_defect (plane z) (E (phi (base z)) (u (phi (base z))))).
Local Notation bulk := (fun z : L => pull W0 z * en z).
Local Notation edge := (fun z : L => pull tail z * en z).
Local Notation stress := (fun z : L => pull gg z * (tilt z - radial z)).

(** Source for [aer_gaussian_radial_integrable]: blueprint lt:gaussian.
    The extension of the frame vector is needed only to verify
    continuity. The integral contains the vector on the chart. *)
Lemma aer_gaussian_radial_integrable :
  summable_real_functions V0 (fun z => pull gg z * radial z).
Proof.
have [v [cv same]] := aer_chart_direction_extension chart ck ka x s
  (aer_gaussian_neighbourhood geo) (aer_gaussian_frame_class geo).
have cont := @continuous_function_composition [the topologicalType of L] X X
  base v (aer_base_continuous tube) cv.
pose r z := aer_radial_defect (plane z) (v (base z)).
have cr : continuous (r : L -> line) := aer_bundle_radial_defect cont.
have eqn : (fun z => pull gg z * radial z) = (fun z => pull gg z * r z).
  apply: funext=> z; case: (pselect (patch (base z)))=> pz.
  - have [y ky eqn] := pz.
    by rewrite /r -eqn (same _ ky) (norm_coordinate_cancel chart (ka ky)).
  by rewrite (aer_chart_lift_off _ _ pz) !mul0r.
rewrite eqn.
have off y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
apply: (aer_patch_bundle_weight
  (aer_local_gaussian_test x s ck (aer_chart_cutoff_continuous cut) off).1 _ cr).
by move=> y ny; rewrite /aer_local_gaussian (off _ ny) mul0r.
Qed.
(** Source for [aer_gaussian_bundle_integrals]: blueprint lt:gaussian.
    The values are unscaled. A single volume factor will multiply
    all the terms of the first variation. *)
Theorem aer_gaussian_bundle_integrals :
  exists b c u0 v0 : R,
    [ /\ int (fun z => pull gg z * tilt z) b,
      int (fun z => pull gg z * radial z) c,
      int stress (b-c), int bulk u0 & int edge v0 ].
Proof.
have cf := aer_chart_cutoff_continuous cut.
have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have kg := aer_local_gaussian_test x s ck cf fo.
have kw := aer_gaussian_weight_test x ck cf fo sp.
have ke := aer_gaussian_weight_test x ck (aer_cutoff_envelope cut) eo sp.
have go y (ny : ~ K y) : gg y = 0 by rewrite /aer_local_gaussian (fo _ ny) mul0r.
have wo y (ny : ~ K y) : W0 y = 0 by rewrite /aer_gaussian_weight (go _ ny) mul0r.
have toff y (ny : ~ K y) : tail y = 0.
  by rewrite /aer_gaussian_weight /aer_local_gaussian (eo _ ny) !mul0r.
have [b ib] := aer_patch_bundle_weight kg.1 go (@aer_tube_tilt_continuous R n m S U k tube).
have [c ic] := aer_gaussian_radial_integrable.
have [u0 iu] := aer_patch_bundle_error kw.1 wo.
have [v0 iv] := aer_patch_bundle_error ke.1 toff.
exists b,c,u0,v0; split=> //.
have [_ [_ [_ [_ [_ [integral _]]]]]] := setting.
have eqn : stress = (fun z => pull gg z * tilt z - pull gg z * radial z).
  by apply: funext=> z; rewrite mulrBr.
by rewrite eqn; exact (real_total_integral_subtract integral.1.1 ib ic).
Qed.
End GaussianBundle.
