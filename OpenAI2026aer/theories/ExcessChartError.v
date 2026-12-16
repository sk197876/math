(** OpenAI (2026), Section 5.3.
    Integrate the two height tests on the same patch. *)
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
  ExcessGeometric ExcessGeometricHeight ExcessGeometricTotal ExcessCurvedError
  ExcessGaussianDerivatives.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.



Section ExcessChartError.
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
Variables H1 B1 : R.
Local Notation scaled y := (aer_gaussian_weight x s f y).
Local Notation price z := (@aer_excess_geometric_constant R n * B1 *
  (aer_excess_geometric_budget s (G1 z) (u0 z) (en z) (bulk z) (tail z))).
Local Notation inside z := (patch (base z) /\ dist z <= H1).
Hypotheses (sp : 0 < s) (s1 : s <= 1)
  (far : forall y, 5 < mdist x y -> f y = 0)
  (flat : curved = false -> d = 0)
  (bn : 0 <= B1) (b1 : B1 <= 1)
  (budget : curved = true -> forall r, 0 <= r <= H1 ->
    [ /\ 0 <= d <= B1, c*(l+r) <= B1, 8*C0 * l <= B1,
      4*d+2*k*r <= B1 & j0 * l <= B1 ])
  (bounds : forall w, [ /\ 0 <= Gamma w <= s^+2, NZ (grad w) <= 2,
    NZ (grad w)^+2 <= 4*Gamma w & OV (Hess w) <= 12 ]).

Local Lemma excess_chart_error z Da b g D1 r0 r1 r2 r3 :
    inside z -> curved = true ->
    is_norm_class_one_field NT NT setT field Da ->
    NT (b (point z)) <= eta (point z) ->
    aer_horizontal_components S A K psi M E F l d field Da g D1 ->
    `|r0| <= c*(l+dist z)*(aer_scaled_density tube Xi g D1 D0 curved l z) +
      (n%:R*(2*d*NT (field (point z)))+
        6*d*(NT (field (point z))+OT (Da (point z)))*tilt z) ->
    `|r1| <= NZ (v0 z)*((8*C0 * l*Num.sqrt (ref z)+
      (d+2*k*dist z)*Num.sqrt (tilt z))*NT (field (point z))) ->
    `|r2| <= j0*aer_normal_test_error l (NZ (v0 z)) (OV (Hess (val z))) (dist z)
      (tilt z) (N (hm (base z))) ->
    `|r3| <= (4*d+2*k*dist z)*NZ (v0 z)*OX (mblock z)*NT (basegrad b (point z)) ->
    `|u0 z*r0+r1|+s^+2* `|G1 z*r2+r3| <= price z.
Proof.
move=> [pz close] yes da bb comp first second third last.
have [ky py _ ml _] := aer_excess_chart_blocks geo tube gauge pz.
have nd := inner_norm_nonnegative hB (disp (pos z)).
have [dd short size shear end0] := budget yes (introT andP (conj nd close)).
have [an v2 sq der0] := bounds (val z).
have [low cap] := andP an.
have gn : 0 <= G1 z := mulr_ge0 (andP (aer_cutoff_values cut _)).1
  (ltW (aer_gaussian_positive x m sp _)).
have tn := @aer_gaussian_weight_nonnegative R m x s sp eta (point z)
  (aer_cutoff_positive cut _).
have wn := @aer_tube_weight_nonnegative R n m S U Xi D0 curved z.
have kn := aer_tube_curvature tube.
have cp : 0 <= c by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n R 4) kn).
have jp : 0 <= j0 := le_trans ler01 (@aer_normal_constant_ge1 R m n C0 k).
have re : dist z^+2 <= ref z.
  by rewrite /aer_tube_weight /aer_reference_weight yes -addrA lerDl addr_ge0 ?sqr_ge0.
have he : N (hm (base z))^+2 <= ref z.
  rewrite /aer_tube_weight /aer_reference_weight yes.
  by rewrite [in leRHS]addrC addrA [in leRHS]addrC lerDl addr_ge0 ?sqr_ge0.
have [val0 five] := @aer_excess_cutoff_field R m x s K h f eta df sp cut
  (point z) (@far (point z)).
have dd0 := @aer_excess_cutoff_derivative R m x s K h f eta df sp s1 cut
  (point z) (Da (point z)) (norm_class_one_differential da (a:=point z) I).
have du := @aer_excess_cutoff_gradient R m x s K h f eta df sp cut (point z)
  (b (point z)) bb.
have [val1 val2 _ _] := aer_components_bounds comp ky.
rewrite py in val1 val2.
exact (@aer_excess_curved_error R n s (G1 z) (u0 z) (tilt z) (ref z)
  (bulk z) (tail z) (NT (T0 z)) (NZ (v0 z)) sp s1 gn low cap
  (aer_tube_tilt_nonnegative tube z) wn tn (inner_norm_nonnegative hA _)
  (inner_norm_nonnegative hZ _) v2 sq (lexx _) l k d c C0 B1 (dist z)
  (N (hm (base z))) (aer_gaussian_scale geo) kn dd b1 nd
  (inner_norm_nonnegative hB _) re he cp short size shear
  (NT (field (point z))) (OT (Da (point z))) (N (g (base z)))
  (ON (H0 D1 (base z))) (OX (mblock z)) (OV (Hess (val z)))
  (NT (basegrad b (point z))) j0 val0 five dd0 val1 val2 ml der0
  (inner_norm_nonnegative hA _) du jp end0 _ _ _ _ first second third last).
Qed.

Local Lemma excess_chart_price z : 0 <= price z.
Proof.
have gn : 0 <= G1 z := mulr_ge0 (andP (aer_cutoff_values cut _)).1
  (ltW (aer_gaussian_positive x m sp _)).
have tn := @aer_gaussian_weight_nonnegative R m x s sp eta (point z)
  (aer_cutoff_positive cut _).
have [an _ _ _] := bounds (val z).
have en0 := addr_ge0 (aer_tube_tilt_nonnegative tube z)
  (@aer_tube_weight_nonnegative R n m S U Xi D0 curved z).
have gb : G1 z <= bulk z by rewrite /aer_gaussian_weight ler_peMr // lerDl sqr_ge0.
have [up _ _ _ _] := @aer_excess_budget_order R s (G1 z) (u0 z) (en z)
  (bulk z) (tail z) gn (andP an).1 en0 gb tn.
apply: (mulr_ge0 _ up); apply: (mulr_ge0 _ bn).
by rewrite /aer_excess_geometric_constant addr_ge0 ?mulr_ge0 ?ler0n.
Qed.

(** Source for [aer_excess_chart_tests]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    The two errors are zero outside the patch. The bound
    inside it is needed only up to the height of the support. *)
Theorem aer_excess_chart_tests :
    exists (Da : T -> Hom T T) (b : T -> T) (i k0 : L -> R),
    is_norm_class_one_field NT NT setT field Da /\
    (forall y, NT (b y) <= eta y) /\
    int (fun z => hor Da z+i z) 0 /\ int (fun z => ver b z+k0 z) 0 /\
    (forall z, ~ patch (base z) -> i z = 0 /\ k0 z = 0) /\
    forall z, inside z -> `|i z|+s^+2* `|k0 z| <= price z.
Proof.
have ca := aer_cutoff_field_class s cut.
destruct ((@norm_class_firstP R T T NT NT GT GT setT field).1 ca) as [Da da].
have oa y (ny : ~ K y) : field y = 0.
  by rewrite /aer_cutoff_field (aer_cutoff_outside cut ny).1 scale0r.
destruct (aer_local_gaussian_gradient s cut) as [L0 [b [dl bound grad0]]].
have og y (ny : ~ K y) : Gf s y = 0.
  by rewrite /aer_local_gaussian (aer_cutoff_outside cut ny).1 mul0r.
destruct (aer_lemma_2_10_horizontal geo tube setting da oa mn sw dz gauge dG)
  as [g [D1 [comp [r0 [r1 [ih oh h0 h1 fh]]]]]].
destruct (aer_lemma_2_10_normal_curved geo tube setting sw dz frame gauge
  di dl og der grad0 mn) as [r2 [r3 [iv ov v1 v2 fv]]].
exists Da,b,(fun z => u0 z*r0 z+r1 z),(fun z => G1 z*r2 z+r3 z).
split; first exact da.
split; first exact bound.
split; first exact ih.
split; first exact iv.
split.
- move=> z out; have [-> ->] := oh z out.
  have [-> ->] := ov z out.
  by rewrite !mulr0 !add0r.
move=> z in0.
case yes: curved; last first.
  rewrite -yes.
  have [-> ->] := fh yes (flat yes) z.
  have [-> ->] := fv yes (flat yes) z.
  by rewrite !mulr0 !add0r !normr0 mulr0 addr0; exact (excess_chart_price z).
rewrite -yes.
have pz := in0.1.
have hh := @h0 z pz.
have ll := @h1 z pz _ (inner_norm_nonnegative hZ (v0 z))
  (fun w => ltac:(rewrite rep; exact (inner_cauchy hZ _ _))).
have vv := @v1 z pz.
have ww := @v2 z pz.
rewrite yes in hh ll vv ww.
rewrite -[in aer_scaled_density _ _ _ _ _ true _ _]yes in hh.
rewrite -[in aer_tube_weight _ _ _ true _]yes in ll.
exact (@excess_chart_error z Da b g D1 _ _ _ _ in0 yes da (bound _) comp hh ll vv ww).
Qed.
End ExcessChartError.
