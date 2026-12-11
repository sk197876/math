(** Federer (1969), 4.2.26, p. 430. Every rectifiable current
    has a representative modulo the positive integer nu. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormDifferentialUP HilbertFormCompactness NormMetric
  CurrentSpaces CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  IntegralCurrentClassesUP HausdorffMeasure
  MetricDensities MeasureAlmostUP PartialFunctionUP
  NuRepresentativeDefinition NuRepresentativePositiveDecomposition
  NuRepresentativeZeroDecomposition NuRepresentativeMetricDensity
  NuRepresentativeZeroMetricDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [federer_4_2_26_representative_density]:
    the equivalent almost-everywhere bound in Federer 4.2.26,
    p. 430, in every degree including zero. *)
Theorem federer_4_2_26_representative_density (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (nu : nat) (hnu : (0 < nu)%N)
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R (inner_metric_space
    (@euclidean_inner_productP R n)) m in
  let G := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
  @is_rectifiable_current R h2 n U hU m T ->
  (@nu_representative R h2 n U hU nu m T <->
   measure_almost_everywhere_on H U [set x | exists t : \bar R,
     partial_function_graph (@metric_density R XT m G) x t /\
     (t <= ((nu%:R / 2)%R)%:E)%E]).
Proof.
case: m T hT => [|d] T hT.
- exact: (@nu_representative_zero_density_iff R h2 n U hU nu hnu T hT).
exact: (@nu_representative_metric_density_iff R h2 n d.+1 U hU nu hnu
  (ltn0Sn d) T hT).
Qed.

(** Source for [federer_4_2_26_representative_decomposition]:
    the first paragraph of Federer 4.2.26, p. 430. The coefficient
    removed is an integer multiple of an actual rectifiable
    current on the original open U. *)
Theorem federer_4_2_26_representative_decomposition (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (nu : nat) (hnu : (0 < nu)%N)
    (T : @current_space R h2 n U hU m) :
  @is_rectifiable_current R h2 n U hU m T ->
  exists S Q : @current_space R h2 n U hU m,
    @nu_representative R h2 n U hU nu m S /\
    @is_rectifiable_current R h2 n U hU m Q /\
    T = S + (nu%:R : R) *: Q.
Proof.
case: m T => [|d] T hT.
- exact: (@nu_representative_zero_decomposition R h2 n U hU nu hnu T hT).
exact: (@nu_representative_positive_decomposition R h2 n d U hU nu hnu T hT).
Qed.
