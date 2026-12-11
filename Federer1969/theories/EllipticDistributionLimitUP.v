(** Federer (1969), 5.2.2, p. 533. State distributional
    convergence against the original scalar tests and
    compact-uniform convergence on the open domain. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP RealNormUP RealMetricBackground
  Distributions MeasureSubsetIntegral SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarDistributionLimit.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation HX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm HX).
Local Notation GX := (inner_norm_real_norm HX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space HX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation DD := (@distribution_space R X R^o _ _ GX GS U hU).
Local Notation test_value := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation dist_value := (@distribution_value R X R^o _ _ GX GS U hU).
Local Notation mu := (@euclidean_lebesgue_measure R m).

(** Source for [is_elliptic_scalar_distribution_density]: Federer
    5.2.2, p. 533, conclusion T(phi) equals the integral
    of g times phi. The original distribution determines the
    value for every test on U. *)
Definition is_elliptic_scalar_distribution_density (D : DD) (g : X -> R^o) :=
  forall phi : DT, is_measure_subset_integral mu [set x : T | U x]
    (real_total_integrand (fun x => g x * test_value phi x)) (dist_value D phi)%:E.

(** Source for [is_elliptic_scalar_distribution_limit]: Federer
    5.2.2, p. 533, the hypothesis on the test integrals.
    Each approximating integral is finite and the scalar
    sequence converges to the specified distribution value. *)
Definition is_elliptic_scalar_distribution_limit (D : DD)
    (g : nat -> X -> R^o) :=
  forall phi : DT, exists a : nat -> real_line_metric R,
    (forall i, is_measure_subset_integral mu [set x : T | U x]
      (real_total_integrand (fun x => g i x * test_value phi x)) (a i)%:E) /\
    a @ \oo --> (dist_value D phi : real_line_metric R).
End ScalarDistributionLimit.

(** Source for [elliptic_compact_uniform_limit_on]: Federer 5.2.2,
    p. 533, last assertion. The eventual index may depend on the
    compact set and the error, while all points of the compact
    set use the same index. *)
Definition elliptic_compact_uniform_limit_on (R : realType)
    (X : topologicalType) (Y : metricType R)
    (U : set X) (f : nat -> X -> Y) (g : X -> Y) :=
  forall K, compact K -> K `<=` U -> forall e : R, 0 < e ->
    eventually [set i | forall x, K x -> mdist (g x) (f i x) < e].
