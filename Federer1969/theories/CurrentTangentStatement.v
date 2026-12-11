(** Federer (1969), 4.3.17(1), pp. 457–458. The limiting plane
    current acts by the actual Hausdorff measure on Tan^m with
    the constant original signed orientation times its density. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness ExteriorGrading CurrentSpaces
  CurrentDomain CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOrientationSealed CurrentDensityAction EuclideanFullDomainMeasure
  HausdorffMeasure MetricDensities MeasureApproximateTangentUP
  MeasureAlmostUP MeasureRestriction PartialFunctionUP
  CurrentTangentLocalFlat CurrentTangentRescaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation H := (@hausdorff_measure R IT m).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation Gamma := (@CurrentOpenAmbientVariation.value R h2 n m
  Full hFull T hT).
Local Notation orient := (@CurrentOrientation.value R h2 n m Full hFull T hT).

(** Source for [current_has_original_tangent_limit]: the pointwise
    displayed conclusion of Federer 4.3.17(1), p. 457, with the
    exact local flat neighbourhoods of 4.3.16. *)
Definition current_has_original_tangent_limit (b : X) : Prop :=
  exists (d : R) (v : exterior_power X m) (P : C),
    0 < d /\
    partial_function_graph (@metric_density R XT m Gamma) b d%:E /\
    partial_function_graph orient (@euclidean_full_domain_point R n b) v /\
    @is_current_density_action R h2 n m
      (measure_restrict H (measure_approximate_tangent_cone hNX Gamma m b))
      (fun _ => d *: v) P /\
    @is_current_local_flat_limit_at_infinity R h2 n m
      (fun r hr => @current_tangent_rescale R h2 n m b r hr T) P.

(** Source for [current_has_original_tangent_limit_almost]: the
    exact H^m-almost-everywhere qualification in the positive
    upper-density set in Federer 4.3.17(1), p. 457. *)
Definition current_has_original_tangent_limit_almost : Prop :=
  measure_almost_everywhere_on H
    [set b : X | (0 < @upper_metric_density R XT m Gamma b)%E]
    current_has_original_tangent_limit.
End CurrentTangentStatement.
