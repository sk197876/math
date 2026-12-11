(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 387:
    the original Hausdorff-summable multivector field has
    compact support in U. Its nonzero locus
    is rectifiable and its simple values are
    associated with the actual approximate tangent almost
    everywhere. No integer multiplicity is required. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AssociatedSubspace CurrentCoefficientNorms
  SmoothCompactSet PartialFunctionUP PartialFunctionBasic MeasureUP
  MeasureAlmostUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  HausdorffMeasure RectifiableSetUP MeasureRestriction MeasureApproximateTangentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_field_locus]: W={x:xi(x)<>0},
    the literal set in 4.1.30, p. 387. *)
Definition current_rectifiable_field_locus (R:realType) n m
    (xi:R_n R n->exterior_power (R_n R n) m):set (R_n R n):=
  [set x|xi x!=0].

(** Source for [is_current_rectifiable_field]: all original field
    hypotheses in 4.1.30, p. 387. Summability
    uses the original mass norm on the finite
    coefficient space; it agrees almost everywhere with
    the Euclidean exterior norm for these simple values.
    No normality, current representation or integer length
    is an input to this independent predicate. *)
Record is_current_rectifiable_field (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m):Prop:={
  (** Source: xi is H^m measurable, 4.1.30, p. 387. *)
  current_rectifiable_field_measurable:
    is_measure_measurable_function
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
      (partial_function_total (fun x=>
        (xi x:real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))));
  (** Source: xi is H^m summable, 4.1.30, p. 387. *)
  current_rectifiable_field_summable:
    exists b:R,is_measure_integral
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
      (real_total_integrand (fun x=>@current_vector_mass R h2 n m (xi x))) b%:E;
  (** Source: spt xi is contained in the original
      compact K subset U, 4.1.30, p. 387. *)
  current_rectifiable_field_outside:forall x,~smooth_compact_carrier K x->xi x=0;
  (** Source: the nonzero locus W is (H^m,m)
      rectifiable, 4.1.30, p. 387. *)
  current_rectifiable_field_rectifiable:
    @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R n))
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m) m
      (current_rectifiable_field_locus xi);
  (** Source: xi is simple and associated with the
      original approximate tangent almost everywhere on W,
      4.1.30, p. 387. Values outside W are zero. *)
  current_rectifiable_field_tangent:
    measure_almost_everywhere_on
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
      (current_rectifiable_field_locus xi) [set x|
        simple (xi x) /\
        measure_approximate_tangent_cone
          (inner_norm_real_norm (@euclidean_inner_productP R n))
          (measure_restrict
            (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
            (current_rectifiable_field_locus xi)) m x=
          [set v|FedererSimple.T (xi x) v]]
}.
