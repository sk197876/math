(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    select the proved real chart density behind
    an opaque interface. Its original transfer and
    size laws expose no coefficient, orientation or
    existence witness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms SmoothCompactSet MeasureIntegralUP
  SummableRealFunctionUP HausdorffMeasure RectifiableCompactChartsUP
  CompactSummableMultivectors CurrentRectifiableFieldUP RectifiableChartDensityUP
  RectifiableChartDensityExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Module Type RectifiableChartDensitySignature.
(** Source for [value]: the real Omega source density in the
    one-chart proof of 4.1.30, p. 388. *)
Parameter value:forall (R:realType) (h2:(1+1:R)!=0) m n (lambda:R)
  (U:set (R_n R n))
  (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
  (xi:R_n R n->exterior_power (R_n R n) m)
  (C:set (R_n R m)) (f:R_n R m->R_n R n) (b:R),
  1<lambda->@is_current_rectifiable_field R h2 n m U K xi->
  is_uniform_compact_rectifiable_chart lambda C f->
  f @` C `<=` current_rectifiable_field_locus xi->
  is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (real_total_integrand (fun y=>@current_vector_mass R h2 n m (xi y))) b%:E->
  @compact_summable_multivector_space R h2 m m (fun _=>True)
    (fun (x:R_n R m) (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) x).
(** Source for [laws]: every original source-density transfer, tangent,
    support and finite size clause, 4.1.30, p. 388. *)
Parameter laws:forall (R:realType) (h2:(1+1:R)!=0) m n (lambda:R)
  (U:set (R_n R n))
  (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
  (xi:R_n R n->exterior_power (R_n R n) m)
  (C:set (R_n R m)) (f:R_n R m->R_n R n) (b:R)
  (hLambda:1<lambda) (hXi:@is_current_rectifiable_field R h2 n m U K xi)
  (hChart:is_uniform_compact_rectifiable_chart lambda C f)
  (hImage:f @` C `<=` current_rectifiable_field_locus xi)
  (hIntegral:is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (real_total_integrand (fun y=>@current_vector_mass R h2 n m (xi y))) b%:E),
  @is_rectifiable_chart_density R h2 m n lambda
    (current_rectifiable_field_locus xi) C f xi b
    (@value R h2 m n lambda U K xi C f b hLambda hXi hChart hImage hIntegral).
End RectifiableChartDensitySignature.

Module RectifiableChartDensity:RectifiableChartDensitySignature.
(** Source for [value]: choose the original one-chart density after
    its independent existence proof, 4.1.30, p. 388. *)
Definition value (R:realType) (h2:(1+1:R)!=0) m n (lambda:R)
    (U:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R m)) (f:R_n R m->R_n R n) (b:R)
    (hLambda:1<lambda) (hXi:@is_current_rectifiable_field R h2 n m U K xi)
    (hChart:is_uniform_compact_rectifiable_chart lambda C f)
    (hImage:f @` C `<=` current_rectifiable_field_locus xi)
    (hIntegral:is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      (real_total_integrand (fun y=>@current_vector_mass R h2 n m (xi y))) b%:E):=
  projT1 (cid (@rectifiable_chart_density_exists R h2 m n lambda U K xi C f b
    hLambda hXi hChart hImage hIntegral)).
(** Source for [laws]: the actual original chart laws, with
    the existence witness hidden, 4.1.30, p. 388. *)
Lemma laws (R:realType) (h2:(1+1:R)!=0) m n (lambda:R)
    (U:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R m)) (f:R_n R m->R_n R n) (b:R)
    (hLambda:1<lambda) (hXi:@is_current_rectifiable_field R h2 n m U K xi)
    (hChart:is_uniform_compact_rectifiable_chart lambda C f)
    (hImage:f @` C `<=` current_rectifiable_field_locus xi)
    (hIntegral:is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      (real_total_integrand (fun y=>@current_vector_mass R h2 n m (xi y))) b%:E):
  @is_rectifiable_chart_density R h2 m n lambda
    (current_rectifiable_field_locus xi) C f xi b
    (@value R h2 m n lambda U K xi C f b hLambda hXi hChart hImage hIntegral).
Proof.
exact:(projT2 (cid (@rectifiable_chart_density_exists R h2 m n lambda U K xi C f b
  hLambda hXi hChart hImage hIntegral))).
Qed.
End RectifiableChartDensity.
