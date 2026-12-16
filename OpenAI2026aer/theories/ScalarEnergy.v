(** OpenAI (2026), Lemma 2.5. Integrate the sum of the
    two error densities over a compact part of the base. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarEnergy.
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

(** Source for [aer_scalar_patch_weight]: blueprint eq:st:measures.
    Compute the projected mass of K by a characteristic function
    on the bundle. *)
Lemma aer_scalar_patch_weight (w : L -> line) :
  (forall z, 0 <= w z) -> continuous w ->
  exists b : R, proj w K = b%:E /\ int (fun z => chi (base z) * w z) b.
Proof.
move=> wn cw.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have bc := (@borel_iff_characteristic_borel R X K).1 bk.
have bd y : `|chi y| <= 1.
  case: (pselect (K y))=> ky.
  - by rewrite (characteristic_on_set laws ky) normr1.
  by rewrite (characteristic_off_set laws ky) normr0 ler01.
have out y (ny : ~ K y) : chi y = 0 := characteristic_off_set laws ny.
have [b [bi ci]] := aer_image_weight_integral var smooth proper ck ks
  bc ler01 bd out wn cw.
have cf : continuous base := aer_projected_continuous smooth.
have mi := aer_weighted_image_measure var.1 base wn.
have mk := aer_weighted_image_borel var.1 var.2 cf wn bk.
exists b; split=> //.
exact (measure_integral_unique (aer_characteristic_integral mi mk) ci).
Qed.

(** Source for [aer_scalar_patch_energy]: blueprint lt:scalar.
    K is the compact set supporting the field and Z is the
    open image of the outer ball. *)
Lemma aer_scalar_patch_energy (Z : set X) (b : R) :
  K `<=` Z -> (proj tilt Z + proj weight Z <= b%:E)%E ->
  exists t : R, int energy t /\ t <= b.
Proof.
move=> kz mass.
have tn := aer_tube_tilt_nonnegative tube.
have wn := @aer_tube_weight_nonnegative R n m S U Xi D curved.
have ct := @aer_tube_tilt_continuous R n m S U k tube.
have cw := @aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh.
have [a [eq1 ai]] := aer_scalar_patch_weight tn ct.
have [r [eq2 ri]] := aer_scalar_patch_weight wn cw.
exists (a+r); split.
- have same : energy =
    (fun z => chi (base z) * tilt z + chi (base z) * weight z).
    by apply: funext=> z; rewrite mulrDr.
  by rewrite same; exact (real_total_integral_add var.1 ai ri).
have mt := aer_weighted_image_measure var.1 base tn.
have mw := aer_weighted_image_measure var.1 base wn.
rewrite -lee_fin EFinD -eq1 -eq2.
exact (le_trans (leeD (measure_mono mt kz) (measure_mono mw kz)) mass).
Qed.
End ScalarEnergy.
