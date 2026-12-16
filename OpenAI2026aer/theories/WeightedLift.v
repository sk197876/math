(** OpenAI (2026), Lemma 2.7. Estimate the trace of the
    differential of the lift before multiplying by the
    function of the normal coordinates. *)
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
From OpenAI2026aer Require Import LocalStationarity HeightProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedLift.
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
Variable Y : E -> H.
Hypothesis dy : is_norm_class_one_field N N U lift Y.

(** Source for [aer_weighted_lift_off]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The field vanishes wherever
    the projection lies outside its relative support. *)
Lemma aer_weighted_lift_off q : U q -> ~ K (p q) -> lift q = 0.
Proof.
move=> uq out.
rewrite /aer_lift (@off _ (aer_tube_range tube uq) out).
have zero : @euclidean_adjoint R n 0 = 0 := lin0 (@euclidean_adjoint_linear R n).
by rewrite (lin0 (hom_linear _)) zero hom_zeroE subrr.
Qed.

(** Source for [aer_weighted_lift_length]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Only the length of the field
    enters the term containing the derivative of the multiplier. *)
Lemma aer_weighted_lift_length q :
  U q -> N (lift q) <= 2*N (f (p q)).
Proof.
move=> uq.
have sy := aer_tube_range tube uq.
have dp := norm_class_one_differential smooth uq.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have [A [R0 [_ _ _ pair [_ small _ _ _]]]] :=
  @aer_nearest_differential R n m S U k tube q uq (P q) dp b form.
have shape v w : B (A v) w = B (Xi (p q) v w) (q-p q).
  by rewrite (@tensor _ sy b form) pair.
rewrite (aer_lift_value f shape).
have a1 : ON A <= 1 by lra.
have est := hom_operator_norm_bound hB hB basis A (f (p q)).
have le := ler_wpM2r (inner_norm_nonnegative hB (f (p q))) a1.
rewrite mul1r in le.
apply: (le_trans (inner_norm_triangle hB _ _)).
by rewrite inner_normN mulr_natl mulr2n; exact (lerD (lexx _) (le_trans est le)).
Qed.
(** Source for [aer_weighted_lift_error]: blueprint lt:config,
    eq:lt:multiplier-oscillation. In the flat case the error
    after subtracting the tilt term is zero. *)
Lemma aer_weighted_lift_error z :
  `|d z - test z - tr Y z| <= (2+cc)*H0*energy z.
Proof.
have df := @norm_class_one_differential _ _ _ _ _ _ _ _ field (base z) I.
have dY := norm_class_one_differential dy (set_valP z).
case: (pselect (curved = true))=> iscurved.
- apply: (le_trans (@aer_lift_error R n m S U k tube Xi f tensor D mn high dh curv tang
    (pos z) (F (base z)) (Y (pos z)) (set_valP z) df dY (plane z))).
  case: (pselect (K (base z)))=> kz.
  + rewrite (characteristic_on_set laws kz) mul1r.
    exact (aer_scalar_variation_bound tube Xi D bound length iscurved kz).
  change (err z <= (2+cc)*H0*energy z).
  cbv beta.
  by rewrite (characteristic_off_set laws kz) mul0r mulr0
    (aer_variation_density_off tube ck field off D kz).
rewrite (@aer_flat_lift_identity R n m S U k tube Xi f tensor (flat (negbTE (introN idP iscurved)))
  D mn high dh tang (pos z) (F (base z)) (Y (pos z)) (set_valP z) df dY (plane z))
  subrr normr0.
have cn := @aer_scalar_curvature_nonnegative R m k (aer_tube_curvature tube).
case: (pselect (K (base z)))=> kz.
- rewrite (characteristic_on_set laws kz) mul1r.
  have en0 := addr_ge0 (aer_tube_tilt_nonnegative tube z)
    (@aer_tube_weight_nonnegative R n m S U Xi D curved z).
  by rewrite !mulr_ge0 // addr_ge0 ?ler0n.
by rewrite (characteristic_off_set laws kz) mul0r mulr0.
Qed.
Hypothesis divergence : forall y, K y -> `|IP (F y) (tau y)| <= H0.

(** Source for [aer_weighted_lift_trace]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Insert the projection Jacobian
    in the trace and estimate the difference by Lemma 2.3. *)
Lemma aer_weighted_lift_trace z :
  `|d z * Jp z - tr Y z| <= cost*H0*energy z.
Proof.
have est := aer_weighted_lift_error z.
have tb : `|test z| <= H0*energy z.
  case: (pselect (K (base z)))=> kz.
  - rewrite (characteristic_on_set laws kz) mul1r.
    exact (aer_scalar_tilt_bound tube Xi D curved bound kz).
  rewrite (characteristic_off_set laws kz) mul0r mulr0.
  by rewrite (aer_tilt_test_off surface field ck off (plane z) (into z) kz) normr0.
have jb : `|d z * (Jp z - 1)| <= M*(1+M*k^+2)*H0*energy z.
  case: (pselect (K (base z)))=> kz.
  - rewrite (characteristic_on_set laws kz) mul1r normrM.
    have jac := @aer_tube_weight_error R n m S U k tube Xi D curved tensor flat mn P smooth z.
    rewrite mulrAC mulrC.
    exact (ler_pM (normr_ge0 _) (normr_ge0 _) jac (divergence kz)).
  have zero := aer_base_divergence_off surface ck field off kz.
  rewrite /aer_base_divergence (asboolT (into z)) in zero.
  by rewrite zero (characteristic_off_set laws kz) !mul0r mulr0 normr0.
rewrite (_ : d z * Jp z - tr Y z =
  (d z - test z - tr Y z) + test z + d z * (Jp z - 1)); last by ring.
apply: (le_trans (ler_normD _ _)).
apply: (le_trans (lerD (le_trans (ler_normD _ _) (lerD est tb)) jb)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End WeightedLift.
