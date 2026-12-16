(** OpenAI (2026), Lemma 2.7. The term in the first variation
    that contains the differential of the multiplier. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.

From mathcomp Require Import realfun normedtype.
From Federer Require Import MetricSubsetBackground InnerNormedTopology RealMetricBackground
  MeasureUP MeasureBasic MeasureSupport MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From OpenAI2026aer Require Import TubeTilt CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian ChartLocal BorelJacobian.
From OpenAI2026aer Require Import VariationContinuity ScaledVariation BundleIntegrals.

From Federer Require Import SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport
  MeasureAlmostBasic LatticeL1ApproximationLaws.
From OpenAI2026aer Require Import VariationTerms LiftStationarity VariationError
  MassExcess FlatTube.

From Federer Require Import TraceDefinition TraceCyclic.
From OpenAI2026aer Require Import TiltSpectrum CurvedVariation ScalarCurvature.

From Federer Require Import MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  CharacteristicBorel TopologicalBorel BorelFunctionUP.
From OpenAI2026aer Require Import WeightedImage ImageComparison.

From OpenAI2026aer Require Import ScalarEnergy ScalarPointwise RealIntegrals.

From Federer Require Import StieltjesDistributionFunction.

From Federer Require Import EuclideanAdjoint InnerNormInequalities.
From Allard Require Import AllardFirstVariation.
From OpenAI2026aer Require Import LocalStationarity HeightProduct WeightedLift.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultiplierLength.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation X := (inner_metric_space hB).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).
Variable U : set X.
Variable k : R.
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation hb := (inner_bilinear hB).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variables (Xi : E -> J) (f : E -> E).
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation surface := (aer_tube_manifold tube).
Local Notation lift := (@aer_lift R n S Xi f).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation IP := (hom_inner hB hB basis).
Variable V : set L -> \bar R.
Hypotheses (var : allard_local_varifold V)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E)
  (proper : @aer_proper_on_support R n m U V p S).
Variable K : set X.
Variable F : E -> H.
Hypotheses (ck : compact K) (ks : K `<=` S)
  (field : is_norm_class_one_field N N setT f F)
  (off : forall y, S y -> ~ K y -> f y = 0)
  (high : @is_euclidean_submanifold R n m 3 S).
Variable D : E -> H.
Variable curved : bool.
Hypotheses (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (tang : forall y, S y -> Tan y (f y)).
Local Notation line := (real_line_metric R).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB basis)).
Local Notation G := (projection_grassmann R n m).
Local Notation plane := (fun z : L => (inc z).2).
Local Notation height := (fun z : L => N (pos z-base z)).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation G0 := (@aer_horizontal_test R n m S F).
Local Notation d := (fun z : L => IP (F (base z)) (tau (base z))).
Local Notation test := (fun z : L => @aer_tilt_test R n m S F (base z) (plane z)).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation weight := (@aer_tube_weight R n m S U Xi D curved).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Local Notation into := (fun z : L => @aer_tube_range R n m S U k tube (pos z) (set_valP z)).
Local Notation err := (aer_variation_density tube f F D).
Local Notation scaled := (aer_scaled_density tube Xi f F D curved).
Local Notation c := (@aer_variation_constant R m k).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p mu).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation div := (@aer_base_divergence R m n S F).
Hypotheses (mn : (m <= n)%N) (curv : @aer_tensor_derivative_bound R n S k Xi)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation proj w := (measure_pushforward base (measure_with_density V (real_total_integrand w))).
Local Notation chi := (@CharacteristicFunction.value R X K).
Local Notation laws := (@CharacteristicFunction.laws R X K).
Local Notation energy := (fun z : L => chi (base z) * (tilt z + weight z)).
Variable H0 : R.
Hypotheses (hn : 0 <= H0) (bound : forall y, K y -> ON (G0 y) <= H0)
  (length : forall y, K y -> N (f y) <= H0).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation Jp := (fun z : L => @image_bundle_jacobian R n m P (inc z)).
Local Notation en := (fun z : L => tilt z + weight z).
Local Notation M := ((2:R)^+m).
Local Notation cost := (M*(1+M*k^+2)+3+cc).
Local Notation tr Y z := (IP (Y (pos z)) (set_val (plane z))).

Hypothesis divergence : forall y, K y -> `|IP (F y) (tau y)| <= H0.
Variables (u : E -> R) (Du : E -> Hom E R^o).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation Ju := (fun z : L => u (pos z) * Jp z).
Variables (V0 Lip : R).
Hypotheses (vn : 0 <= V0) (ln : 0 <= Lip)
  (size : forall y, K y -> N (f y) <= V0)
  (du : is_norm_class_one_field N abs U u Du)
  (unit : forall q, U q -> `|u q| <= 1).

(** Source for [aer_horizontal_multiplier]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Restrict the differential to
    projections of vectors tangent to the reference surface. *)
Definition aer_horizontal_multiplier :=
  forall (z : L) (v : E), K (base z) -> tau (base z) v = v ->
    `|Du (pos z) (set_val (plane z) v)| <= Lip*Num.sqrt (en z)*N v.

Variable t : R.
Hypotheses (tp : 0 < t) (der : aer_horizontal_multiplier).
Local Notation root := (fun z : L => t^-1 * energy z + t * chi (base z)).
Local Notation product := (fun z : L => Du (pos z) (set_val (plane z) (lift (pos z)))).

(** Source for [aer_multiplier_root]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Split the square root at t.
    One can minimise over t after integration. *)
Lemma aer_multiplier_root x :
  0 <= x -> Num.sqrt x <= t^-1*x + t.
Proof.
move=> xn.
have sq := sqr_ge0 (Num.sqrt x - t).
have xx := sqr_sqrtr xn.
rewrite -(ler_pM2l tp) mulrDr mulrA mulfV ?(gt_eqF tp) // mul1r.
by nra.
Qed.
(** Source for [aer_multiplier_length]: blueprint lt:config,
    eq:lt:multiplier-oscillation. In chart coordinates V0 carries
    one factor of the radius in addition to the volume factor. *)
Lemma aer_multiplier_length z :
  `|product z| <= 2*V0*Lip * root z.
Proof.
have uq : U (pos z) := set_valP z.
case: (pselect (K (base z)))=> kz; last first.
  by rewrite (aer_weighted_lift_off tube Xi off uq kz) !(lin0 (hom_linear _))
    (characteristic_off_set laws kz) normr0 mul0r !mulr0 addr0 mulr0.
rewrite (characteristic_on_set laws kz) mul1r mulr1.
have fixed := aer_lift_tangent tube tensor tang uq.
apply: (le_trans (@der z _ kz fixed)).
have bd := le_trans (aer_weighted_lift_length tube f tensor smooth uq)
  (ler_wpM2l (ler0n R 2) (size kz)).
have en0 := addr_ge0 (aer_tube_tilt_nonnegative tube z)
  (@aer_tube_weight_nonnegative R n m S U Xi D curved z).
rewrite -[2*V0*Lip*_]mulrA [2*V0*_]mulrC.
apply: (ler_pM (mulr_ge0 ln (sqrtr_ge0 _)) (inner_norm_nonnegative hB _) _ bd).
exact (ler_wpM2l ln (aer_multiplier_root en0)).
Qed.
End MultiplierLength.
