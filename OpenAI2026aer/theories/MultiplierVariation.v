(** OpenAI (2026), Lemma 2.7. Estimate the integral of a
    weighted horizontal divergence over a proper tube. *)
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
From OpenAI2026aer Require Import LocalStationarity HeightProduct WeightedLift MultiplierLength
  MultiplierProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultiplierVariation.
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
Variable t : R.
Hypotheses (tp : 0 < t)
  (der : aer_horizontal_multiplier tube Xi K D curved Du Lip).
Local Notation root := (fun z : L => t^-1 * energy z + t * chi (base z)).
Local Notation majorant := (fun z : L => cost*H0*energy z + 2*V0*Lip * root z).
Variables (Z : set X) (b B0 : R).
Hypotheses (kz : K `<=` Z) (mass : (nu Z <= B0%:E)%E)
  (defect : (proj tilt Z + proj weight Z <= b%:E)%E).

(** Source for [aer_multiplier_mass]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The mass in this estimate is
    the mass of the varifold over K, without a Jacobian. *)
Lemma aer_multiplier_mass :
  exists a : R, int (fun z => chi (base z)) a /\ a <= B0.
Proof.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have mk := @aer_projected_measurable R n m U V var p P smooth K bk.
have mm : is_measure nu := measure_pushforward_is_measure base var.1.
have ub := le_trans (measure_mono mm kz) mass.
have fk : nu K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mm _)).
  exact (le_lt_trans ub (ltry _)).
exists (fine (nu K)); rewrite (fineK fk); split; last by rewrite -lee_fin (fineK fk).
have same : (fun z : L => chi (base z)) =
    @CharacteristicFunction.value R L (base @^-1` K).
  apply: funext=> z.
  have law := @CharacteristicFunction.laws R L (base @^-1` K).
  case: (pselect (K (base z)))=> y.
  - by rewrite (characteristic_on_set laws y) (@characteristic_on_set _ _ _ _ law z y).
  by rewrite (characteristic_off_set laws y) (@characteristic_off_set _ _ _ _ law z y).
rewrite same.
exact (aer_characteristic_integral var.1 mk).
Qed.
(** Source for [aer_multiplier_variation]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Leave t free to cover the
    case of zero energy as well. *)
Theorem aer_multiplier_variation r :
  int (fun z => d z * Ju z) r ->
  `|r| <= cost*H0*b + 2*V0*Lip*(t^-1*b + t*B0).
Proof.
move=> ri.
have [a [ai ab]] := aer_multiplier_mass.
have [w [wi wb]] := aer_scalar_patch_energy tensor var proper ck ks high dh smooth kz defect.
have [W [zero est]] := aer_multiplier_product tensor var stationary proper ck ks field off
  high dh tang mn curv flat smooth hn bound length divergence ln size du unit tp der.
have first := real_total_integral_subtract var.1 ri zero.
rewrite subr0 in first.
have second := real_total_integral_add var.1
  (real_total_integral_scale var.1 (cost*H0) wi)
  (real_total_integral_scale var.1 (2*V0*Lip)
    (real_total_integral_add var.1 (real_total_integral_scale var.1 t^-1 wi)
      (real_total_integral_scale var.1 t ai))).
have one x : x <= 1 * (x : R) by rewrite mul1r.
have cmp := @aer_real_integral_bound R L V var.1 _ _ _ _ 1 first second
  (fun z => le_trans (est z) (one _)).
rewrite mul1r in cmp; apply: (le_trans cmp).
have cn := @aer_scalar_curvature_nonnegative R m k (aer_tube_curvature tube).
have m0 : 0 <= M by rewrite exprn_ge0.
have c0 : 0 <= cost := addr_ge0 (addr_ge0
  (mulr_ge0 m0 (addr_ge0 ler01 (mulr_ge0 m0 (sqr_ge0 k)))) (ler0n _ 3)) cn.
apply: lerD (ler_wpM2l (mulr_ge0 c0 hn) wb) _.
apply: (ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n _ 2) vn) ln)).
have ip : 0 <= t^-1 by rewrite invr_ge0 (ltW tp).
exact (lerD (ler_wpM2l ip wb) (ler_wpM2l (ltW tp) ab)).
Qed.
End MultiplierVariation.
