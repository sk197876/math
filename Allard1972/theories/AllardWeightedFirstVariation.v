(** Allard (1972), 4.2 and 5.1(1), pp. 435 and 445.
    Localise a varifold by a smooth nonnegative
    scalar weight. Its first variation is the
    original variation tested on the product field
    minus the integral of the cutoff differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness Hom RealNormUP NormRegularity NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialScalarProduct RealMetricBackground CompactSupportFunctionUP CompactSupportFunctionLattice
  MeasureUP MeasureBasic MeasureDensity RadonMeasureUP RadonBorelRegularity MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP ContinuousRadonDensity ContinuousRealIntegrandMeasurable
  RealFiniteDensityIntegral.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardMeasureDerivative
  AllardImageVarifoldConstruction AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationScalarProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedFirstVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KC := (@compactly_supported_continuous_functions R GB).
Local Notation divergence := (@simplified_first_variation_integrand R n k).
Variables (V : set GB -> \bar R) (chi : X -> R^o).
Local Notation weight := (fun z : GB => chi z.1).
Local Notation WV := (measure_with_density V (real_total_integrand weight)).

Lemma allard_weighted_varifold :
  is_varifold V -> continuous (chi : X -> S) -> (forall x, 0 <= chi x) -> is_varifold WV.
Proof.
move=> [measure_V radon_V] continuous_chi positive_chi.
have continuous_weight : continuous (weight : GB -> S).
  by move=> z; exact: continuous_comp (@grassmann_bundle_point_continuous R n k z) (continuous_chi z.1).
have positive_weight z : 0 <= weight z := positive_chi z.1.
split.
- exact: (measure_with_density_is_measure measure_V
    (@continuous_radon_density_nonnegative R GB V measure_V weight positive_weight)).
- apply: (@continuous_radon_density_radon R GB V measure_V radon_V weight continuous_weight
    positive_weight (@grassmann_bundle_closed_layer R n k) (@grassmann_bundle_open_layer R n k)
    (@grassmann_bundle_closed_layer_compact R n k) (@grassmann_bundle_open_layer_open R n k)).
  + by move=> i z hz; exact: ltW.
  + move=> z _; have [i _ hi] := @grassmann_bundle_open_layer_cover R n k z Logic.I.
    by exists i=> //; exact: ltW.
  + exact: grassmann_bundle_open_layer_cover.
Qed.

Theorem allard_weighted_first_variation (Dchi : X -> Hom E R^o) (g : X -> E) (Dg : X -> Hom E E) :
  is_varifold V -> continuous (chi : X -> S) -> (forall x, 0 <= chi x) ->
  norm_class_all_orders (inner_norm_real_norm IP) (@scalar_absolute_value_norm R) setT chi ->
  (forall x, has_norm_differential N (fun t : R^o => `|t|) setT chi x (Dchi x)) ->
  is_first_variation_test_field setT g Dg ->
  let D := fun x => scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x) in
  let error := fun z : GB => Dchi z.1 ((set_val z.2 : Hom E E) (g z.1)) in
  KC error /\ first_variation WV Dg = first_variation V D-radon_value V error.
Proof.
move=> is_V continuous_chi positive_chi smooth_chi differential_chi test_g D error.
have weighted_varifold := allard_weighted_varifold is_V continuous_chi positive_chi.
have weighted_test := test_field_product smooth_chi differential_chi test_g.
have [measure_V radon_V] := is_V.
have [measure_W radon_W] := weighted_varifold.
have KC_g := @first_variation_integrand_K R n k g Dg test_g.
have KC_product : KC (divergence D).
  exact: (@first_variation_integrand_K R n k _ _ weighted_test).
have continuous_weight (z : GB) : (weight : GB -> S) @ z --> (weight z : S).
  exact: continuous_comp (@grassmann_bundle_point_continuous R n k z) (continuous_chi z.1).
pose f z := divergence Dg z*weight z.
have KC_f : KC f.
  split.
  - by move=> z; exact: (@continuousM R GB _ _ z (KC_g.1 z) (continuous_weight z)).
  - by apply: (@compact_support_unary_operation R GB (divergence Dg) f KC_g.2)=> z hz;
      rewrite /f hz mul0r.
have error_formula : error = (fun z => divergence D z-f z).
  apply: funext=> z; rewrite /D (@allard_first_variation_scalar_product_integrand R n k chi g Dchi Dg z) /f.
  by ring.
have KC_error : KC error.
  rewrite error_formula; split.
  - by move=> z; exact: (@continuousB R R^o GB _ _ z (KC_product.1 z) (KC_f.1 z)).
  - by apply: (@compact_support_binary_operation R GB (divergence D) f _ KC_product.2 KC_f.2)=> z -> ->; rewrite subrr.
have measure_f := @continuous_real_integrand_measurable R GB V _ measure_V
  (radon_borel_regular measure_V radon_V) KC_g.1.
have measure_weight := @continuous_radon_density_measurable R GB V measure_V radon_V weight continuous_weight.
have positive_weight := @continuous_radon_density_nonnegative R GB V measure_V weight (fun z => positive_chi z.1).
have integral_weighted := radon_value_integral measure_W radon_W KC_g.
have integral_f := (@real_finite_density_integral_iff R GB V WV measure_V weight (divergence Dg)
  (measure_with_density_laws V _) measure_weight positive_weight measure_f _).1 integral_weighted.
have value := EFin_inj (measure_integral_unique integral_f (radon_value_integral measure_V radon_V KC_f)).
split; first exact: KC_error.
rewrite /first_variation value error_formula (@radon_value_sub R GB V _ _ measure_V radon_V KC_product KC_f).
by ring.
Qed.

End WeightedFirstVariation.
