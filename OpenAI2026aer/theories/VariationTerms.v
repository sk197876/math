(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Integrability of the four scalar tests. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VariationTerms.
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

(** Source for [aer_variation_density]: blueprint lt:curvedvariation,
    item:lt:cv:main. *)
Definition aer_variation_density (z : L) :=
  @aer_variation_bound R m k (height z) (tilt z) (ON (G0 (base z)))
    (ON (dn (base z))) (N (f (base z))).

(** Source for [aer_scaled_density]: blueprint lt:curvedvariation,
    item:lt:cv:scaled. *)
Definition aer_scaled_density (l : R) (z : L) :=
  (tilt z + weight z) * (ON (G0 (base z)) + l^-1*N (f (base z))).

(** Source for [aer_base_continuous]: blueprint st:setting,
    eq:st:proper. The nearest point map is continuous on the
    bundle over the open tube. *)
Lemma aer_base_continuous : continuous base.
Proof.
have [P smooth] := (@norm_class_firstP R E E N N GN GN U p).1 (aer_nearest_class_one tube).1.
exact: (@aer_projected_continuous R n m U p P smooth).
Qed.

(** Source for [aer_divergence_summable]: blueprint lt:curvedvariation,
    eq:lt:cv:M. *)
Lemma aer_divergence_summable : summable_real_functions V d.
Proof.
have cd := @aer_divergence_continuous R n m S f F surface field
  [the topologicalType of L] base aer_base_continuous into.
apply: (@aer_bundle_summable R n m U S p V var proper K _ ck ks cd)=> z out.
have zero := @aer_base_divergence_off R m n S K f F surface ck field off (base z) out.
by rewrite /aer_base_divergence (asboolT (into z)) in zero.
Qed.

(** Source for [aer_tilt_test_summable]: blueprint lt:curvedvariation,
    item:lt:cv:main. *)
Lemma aer_tilt_test_summable : summable_real_functions V test.
Proof.
have ci : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
have ct : continuous (fun z : L => (set_val (plane z) : HN)).
  move=> z; exact (continuous_comp (ci z) (continuous_comp
    (@grassmann_bundle_plane_continuous R n m (inc z))
    (@metric_subset_inclusion_continuous R HN _ (plane z)))).
have cv := @aer_tilt_test_continuous R n m S f F surface field
  [the topologicalType of L] base aer_base_continuous into plane ct.
apply: (@aer_bundle_summable R n m U S p V var proper K _ ck ks cv)=> z out.
exact: (@aer_tilt_test_off R n m S f F surface field K ck off _ _ (into z) out).
Qed.
(** Source for [aer_test_norms_continuous]: blueprint lt:curvedvariation,
    paragraph preceding eq:lt:cv:stationary. *)
Lemma aer_test_norms_continuous :
  continuous (fun z => (ON (G0 (base z)) : line)) /\
  continuous (fun z => (N (f (base z)) : line)).
Proof.
have cg := @aer_horizontal_continuous R n m S f F surface field
  [the topologicalType of L] base aer_base_continuous into.
have cf0 : continuous (f : X -> X) by move=> y; exact (@aer_class_one_continuous_at R n setT f F field y I).
have cf := @continuous_function_composition [the topologicalType of L] X X
  base f aer_base_continuous cf0.
have norm : continuous (fun x : X => (N x : line)) := norm_continuous.
split; last exact: continuous_function_composition cf norm.
exact: (continuous_function_composition cg (@aer_operator_continuous R n)).
Qed.

(** Source for [aer_variation_density_continuous]: blueprint
    lt:curvedvariation, paragraph following item:lt:cv:scaled. *)
Lemma aer_variation_density_continuous :
  continuous (fun z => (aer_variation_density z : line)).
Proof.
have [cg cf] := aer_test_norms_continuous.
have norm : continuous (fun x : X => (N x : line)) := norm_continuous.
have cr := continuous_function_composition
  (inner_metric_continuousB (@aer_position_continuous R n m U) aer_base_continuous) norm.
have ce := @aer_tube_tilt_continuous R n m S U k tube.
have root := continuous_function_composition ce (@sqrt_continuous R).
have ch := @aer_mean_field_class R n m S Xi surface tensor 1 high.
have cd := @aer_normal_derivative_along R n m S (aer_mean_field Xi) surface
  ch [the topologicalType of L] base aer_base_continuous into D dh.
have co := continuous_function_composition cd (@aer_operator_continuous R n).
change (continuous (fun z => (aer_variation_density z : R^o))).
rewrite /aer_variation_density /aer_variation_bound.
have square : continuous (fun t : R^o => t^+2).
  rewrite (funext (fun t : R^o => expr2 t))=> t; by apply: cvgM; exact: cvg_id.
have sq := @continuous_function_composition [the topologicalType of L] (R^o) (R^o)
  height (fun t => t^+2) cr square.
move=> z.
exact: (cvgD (cvgM (cvgM (cvgM (cvg_cst _) (cr z)) (ce z)) (cg z))
  (cvgM (cvgD (cvgD (cvgM (co z) (cr z)) (cvgM (cvg_cst _) (sq z)))
    (cvgM (cvgM (cvg_cst _) (root z)) (cr z))) (cf z))).
Qed.
(** Source for [aer_variation_summable]: blueprint lt:curvedvariation,
    item:lt:cv:main. *)
Lemma aer_variation_summable : summable_real_functions V aer_variation_density.
Proof.
apply: (@aer_bundle_summable R n m U S p V var proper K _ ck ks
  aer_variation_density_continuous)=> z out.
have zero := @aer_horizontal_off R n m S f F surface field K ck off _ (into z) out.
have oz : ON 0 = 0 := real_seminorm_zero GO.1.
by rewrite /aer_variation_density /aer_variation_bound zero oz
  (@off _ (into z) out) inner_norm0 !mulr0 add0r.
Qed.

(** Source for [aer_scaled_summable]: blueprint lt:curvedvariation,
    item:lt:cv:scaled. *)
Lemma aer_scaled_summable (l : R) : summable_real_functions V (aer_scaled_density l).
Proof.
have [cg cf] := aer_test_norms_continuous.
have ce := @aer_tube_tilt_continuous R n m S U k tube.
have cw := @aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh.
have cs : continuous (fun z => (aer_scaled_density l z : line)).
  change (continuous (fun z => (aer_scaled_density l z : R^o))).
  rewrite /aer_scaled_density=> z.
  exact: (cvgM (cvgD (ce z) (cw z)) (cvgD (cg z) (cvgM (cvg_cst _) (cf z)))).
apply: (@aer_bundle_summable R n m U S p V var proper K _ ck ks cs)=> z out.
have zero := @aer_horizontal_off R n m S f F surface field K ck off _ (into z) out.
have oz : ON 0 = 0 := real_seminorm_zero GO.1.
by rewrite /aer_scaled_density zero oz (@off _ (into z) out) inner_norm0 mulr0 add0r mulr0.
Qed.
End VariationTerms.
