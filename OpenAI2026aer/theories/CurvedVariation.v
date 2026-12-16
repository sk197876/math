(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Stationarity on a tube over a reference submanifold. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurvedVariation.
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

(** Source for [aer_scaled_density_nonnegative]: blueprint
    lt:curvedvariation, item:lt:cv:scaled. *)
Lemma aer_scaled_density_nonnegative (l : R) z :
  0 < l -> 0 <= scaled l z.
Proof.
move=> l0; apply: mulr_ge0.
- exact: addr_ge0 (aer_tube_tilt_nonnegative tube z)
    (@aer_tube_weight_nonnegative R n m S U Xi D curved z).
apply: addr_ge0; first exact: hom_operator_norm_nonnegative.
by rewrite mulr_ge0 ?invr_ge0 ?inner_norm_nonnegative ?ltW.
Qed.

(** Source for [aer_variation_density_off]: blueprint lt:curvedvariation,
    final paragraph. *)
Lemma aer_variation_density_off z : ~ K (base z) -> err z = 0.
Proof.
move=> out.
have zero := @aer_horizontal_off R n m S f F surface field K ck off _ (into z) out.
have oz : ON 0 = 0 := real_seminorm_zero GO.1.
by rewrite /aer_variation_density /aer_variation_bound zero oz
  (@off _ (into z) out) inner_norm0 !mulr0 add0r.
Qed.

(** Source for [aer_curved_scale_bound]: blueprint lt:curvedvariation,
    final display. The reference weight contains the square of
    the Hilbert–Schmidt norm of the normal derivative. *)
Lemma aer_curved_scale_bound (l t : R) z :
  curved = true -> 0 < l -> height z <= t ->
  err z <= c * (l+t) * scaled l z.
Proof.
move=> iscurved l0 small.
apply: (@aer_variation_scale R m k _ _ _ _ _ _ l t (aer_tube_curvature tube)
  (inner_norm_nonnegative hB _) (aer_tube_tilt_nonnegative tube z)
  (hom_operator_norm_nonnegative hB hB basis _) (inner_norm_nonnegative hB _) _ l0 small).
rewrite /aer_tube_weight /aer_reference_weight iscurved.
apply: lerD; first by rewrite lerDl sqr_ge0.
exact: (lerXn2r 2 (hom_operator_norm_nonnegative hB hB basis _)
  (normr_ge0 _) (hom_space_operator_le (dn (base z) : HN))).
Qed.
(** Source for [aer_scaled_integral_bound]: blueprint
    lt:curvedvariation, item:lt:cv:scaled. Integrate the pointwise
    comparison on the support of V. *)
Lemma aer_scaled_integral_bound (l t b a : R) :
  curved = true -> 0 < l -> 0 <= t ->
  (forall q, U q -> measure_support mu q -> K (p q) -> N (q-p q) <= t) ->
  int err b -> int (scaled l) a -> b <= c*(l+t)*a.
Proof.
move=> yes l0 t0 bound ie ia.
have large := @real_total_integral_scale R L V var.1 (scaled l) a (c*(l+t)) ia.
rewrite -lee_fin; apply: (summable_total_integral_le_almost var.1 ie large).
apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V)
  _ _ (radon_support_complement_null var.1 var.2))=> z sz.
change (is_true (err z <= c*(l+t)*scaled l z)).
case: (pselect (K (base z)))=> kz.
- have [uq sq] := @aer_bundle_support R n m U V var z sz.
  exact: (aer_curved_scale_bound yes l0 (bound _ uq sq kz)).
have c0 : 0 <= c.
  by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n _ 4) (aer_tube_curvature tube)).
rewrite (aer_variation_density_off kz).
exact: mulr_ge0 (mulr_ge0 c0 (addr_ge0 (ltW l0) t0)) (aer_scaled_density_nonnegative z l0).
Qed.

(** Source for [aer_variation_integrated]: blueprint lt:curvedvariation,
    eq:lt:cv:integrated. The discrepancy is the integral of the
    difference after subtracting the divergence of the lift. *)
Lemma aer_variation_integrated (a b : R) :
  int d a -> int test b ->
  exists Y : E -> H, is_norm_class_one_field N N U lift Y /\
    int (fun z => d z - test z - IP (Y (pos z)) (set_val (plane z))) (a-b).
Proof.
move=> ia ib.
have [Y [smooth iy]] := @aer_stationary_lift R n m S U k tube Xi f tensor V var
  stationary proper K F ck ks field off high.
have diff := real_total_integral_subtract var.1
  (real_total_integral_subtract var.1 ia ib) iy.
exists Y; split=> //; by rewrite subr0 in diff.
Qed.
(** Source for [aer_variation_bound_integral]: blueprint
    lt:curvedvariation, item:lt:cv:main. *)
Lemma aer_variation_bound_integral (a b u : R) :
  int d a -> int test b -> int err u -> `|a-b| <= u.
Proof.
move=> ia ib iu.
have [Y [smooth iy]] := aer_variation_integrated ia ib.
rewrite -[u]mul1r.
apply: (@aer_integral_bound_on_support R L V var.1 var.2 _ _ _ _ 1 iy iu)=> z _.
rewrite mul1r.
exact (@aer_lift_error R n m S U k tube Xi f tensor D mn high dh curv tang
  (pos z) (F (base z)) (Y (pos z)) (set_valP z)
  (norm_class_one_differential field I)
  (norm_class_one_differential smooth (set_valP z)) (plane z)).
Qed.

(** Source for [aer_flat_variation]: blueprint lt:curvedvariation,
    item:lt:cv:flat. Integrate the exact identity without imposing
    a height bound. *)
Lemma aer_flat_variation (a b : R) :
  (forall y, S y -> forall u v, Xi y u v = 0) -> int d a -> int test b -> a = b.
Proof.
move=> no ia ib.
have [Y [smooth iy]] := aer_variation_integrated ia ib.
have zero : (fun z => d z - test z - IP (Y (pos z)) (set_val (plane z))) =
    fun _ => 0.
  apply: funext=> z; apply/eqP; rewrite subr_eq0; apply/eqP.
  exact (@aer_flat_lift_identity R n m S U k tube Xi f tensor no D mn high dh tang
    (pos z) (F (base z)) (Y (pos z)) (set_valP z)
    (norm_class_one_differential field I)
    (norm_class_one_differential smooth (set_valP z)) (plane z)).
rewrite zero in iy.
apply/eqP; rewrite -subr_eq0; apply/eqP.
exact: (EFin_inj (measure_integral_unique iy (real_total_zero_integral var.1))).
Qed.
(** Source for [aer_curved_variation]: OpenAI (2026), Lemma 2.2,
    blueprint lt:curvedvariation, items (1)–(3). Use any compact
    subset K of S containing the relative support of the test
    field. The surface need only be of class three. *)
Theorem aer_curved_variation (Q : R) :
  exists a b u : R,
    [ /\ aer_mass_excess S nu Ha Q div a,
      int test b, int err u, `|a-b| <= u &
      ((forall y, S y -> forall v w, Xi y v w = 0) -> a = b) /\
      forall l t : R, 0 < l -> 0 <= t ->
        (forall q, U q -> measure_support mu q -> K (p q) -> N (q-p q) <= t) ->
        exists v, int (scaled l) v /\ `|a-b| <= c*(l+t)*v ].
Proof.
have [a ia] := aer_divergence_summable tube var proper ck ks field off.
have [b ib] := aer_tilt_test_summable tube var proper ck ks field off.
have [u iu] := aer_variation_summable tube tensor var proper ck ks field off high dh.
have estimate := aer_variation_bound_integral ia ib iu.
exists a,b,u; split=> //.
- exact (@aer_divergence_mass R n m U S p V var surface (aer_tube_range tube)
    K f F ck ks field tang off Q a ia).
split; first by move=> no; exact (aer_flat_variation no ia ib).
move=> l t l0 t0 bound.
have [v iv] := aer_scaled_summable tube tensor var proper ck ks field off high curved dh l.
exists v; split=> //.
case yes: curved.
- exact (le_trans estimate (aer_scaled_integral_bound yes l0 t0 bound iu iv)).
rewrite (aer_flat_variation (flat yes) ia ib) subrr normr0.
have c0 : 0 <= c.
  by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n _ 4) (aer_tube_curvature tube)).
have v0 : 0 <= v.
  rewrite -lee_fin; apply: (summable_total_integral_le_almost var.1
    (real_total_zero_integral var.1) iv).
  apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1)).
  by move=> z _; exact: aer_scaled_density_nonnegative.
exact: (mulr_ge0 (mulr_ge0 c0 (addr_ge0 (ltW l0) t0)) v0).
Qed.
End CurvedVariation.
