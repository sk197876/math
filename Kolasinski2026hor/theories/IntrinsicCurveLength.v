(** MK2, Definition 3.6. The integral of the norm of the actual
    derivative on a compact parameter interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground
  ExtendedRealOrderTopology PartialFunctionUP MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral
  SubsetIntegralAlmostAgreement MeasureIntegralUniqueness LebesgueScalarMeasure
  LipschitzUP LipschitzIntervalRetraction LipschitzCurveAbsoluteContinuity
  StieltjesSubstitution EuclideanCurveDifferentiability RiemannianTensorUP
  RiemannianConstantTensor RiemannianCurveCost RiemannianAdmissibleIntegral
  RiemannianCurveIntervalAgreement FrozenTensorCurveLength.
From MK2 Require Import DerivativeOnSubsets IntervalDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section IntrinsicCurveLength.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (lebesgue_scalar_is_measure R).

(** Source for [mk2_euclidean_tensor]: MK2 3.6 and Federer 3.2.46,
    the ambient constant Euclidean inner product. *)
Definition mk2_euclidean_tensor (_ x y : E) := euclidean_inner_product x y.

(** Source for [mk2_intrinsic_curve_speed]: MK2 3.6, the integrand
    |gamma'(t)| with the precise partial derivative of Definition 3.4. *)
Definition mk2_intrinsic_curve_speed (C : RM -> EM) (a b : R) :
    partial_function RM (extended_real_line R).
Proof.
refine (@Build_partial_function _ _ (fun t z => exists v : E,
  partial_function_graph (@mk2_derivative_on_subset R E N hN `[a,b] C) t v /\
    z = (N v)%:E) _).
move=> t z w [v [hv ->]] [u [hu ->]].
by rewrite (partial_function_single_valued hv hu).
Defined.

(** Source for [mk2_intrinsic_curve_length]: MK2 3.6, integration
    on the actual compact parameter interval. The next theorem
    identifies the upper integral with a genuine finite integral. *)
Definition mk2_intrinsic_curve_length (C : RM -> EM) (a b : R) :=
  measure_subset_upper_integral mu `[a,b] (mk2_intrinsic_curve_speed C a b).

(** Source for [mk2_intrinsic_speed_almost_agreement]: MK2 3.6,
    the speeds have the same defined values off an interval-null
    set by differentiability almost everywhere and endpoint nullity. *)
Lemma mk2_intrinsic_speed_almost_agreement (M : set EM) x y (C : RM -> EM) a b :
  is_riemannian_admissible_curve M x y C a b ->
  measure_almost_everywhere_on mu `[a,b]
    (partial_function_agreement (riemannian_curve_speed mk2_euclidean_tensor C)
      (mk2_intrinsic_curve_speed C a b)).
Proof.
move=> [hab [[L [hL hBound]] _]].
pose D := fun t : RM => C (segment_retraction a b t).
have hD : @is_metric_lipschitz_bound R [the metricType R of RM]
    [the metricType R of EM] setT D L.
  exact: (@metric_curve_retraction_lipschitz R [the metricType R of EM]
    C a b L hab hBound).
have hEq t : (a <= t <= b)%R -> C t = D t.
  move=> ht; exact: esym (metric_curve_retraction_agreement C ht).
have hAgree := (measure_almost_everywhere_on_implication _ _ _).1
  (@riemannian_interval_speed_almost_agreement R n mk2_euclidean_tensor C D a b
    hEq (metric_lipschitz_curve_locally_absolute_continuous hD)).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono hmu _
  (measure_almost_everywhere_and hmu hAgree (scalar_two_endpoints_conull a b))).
move=> t [hAt [hta htb]] ht.
have ht' : (a <= t <= b)%R by move: ht; rewrite /mkset in_itv /=.
have htInside : (a < t < b)%R.
  have /andP [hat htb'] := ht'.
  apply/andP; split; rewrite lt_neqAle; apply/andP; split=> //;
    apply/eqP=> hBad; [exact: hta (esym hBad) | exact: htb hBad].
have [z [_ hC]] := hAt ht.
have [v [hv hValue]] := hC.
exists z; split=> //; exists v; split.
- exact: (@mk2_interval_derivative R E N hN C a b t v htInside).2 hv.
- by rewrite hValue (frozen_tensor_speed_norm hP).
Qed.

(** Source for [mk2_intrinsic_curve_length_integral]: MK2 3.6,
    the displayed integral is genuine and finite for each Lipschitz
    curve in the infimum. It agrees with the constant-tensor integral
    of the same curve in Federer 3.2.46. *)
Theorem mk2_intrinsic_curve_length_integral (M : set EM) x y (C : RM -> EM) a b :
  is_riemannian_admissible_curve M x y C a b ->
  is_measure_subset_integral mu `[a,b] (mk2_intrinsic_curve_speed C a b)
    (mk2_intrinsic_curve_length C a b) /\
  mk2_intrinsic_curve_length C a b < +oo /\
  mk2_intrinsic_curve_length C a b = riemannian_curve_cost mk2_euclidean_tensor C a b.
Proof.
move=> hC.
have hFull : is_riemannian_admissible_curve setT x y C a b.
  by move: hC=> [hab [hLip [hImage [hStart hEnd]]]]; repeat split=> //.
have [hI hFin] := @riemannian_admissible_curve_finite_integral R n setT
  mk2_euclidean_tensor (riemannian_constant_tensor hP) x y C a b hFull.
have hIMK2 := @subset_integral_almost_agreement R [the choiceType of RM] mu hmu
  `[a,b] _ _ _ (mk2_intrinsic_speed_almost_agreement hC) hI.
have hCost : mk2_intrinsic_curve_length C a b =
    riemannian_curve_cost mk2_euclidean_tensor C a b.
  exact: measure_upper_integral_unique (measure_upper_integral_specification _ _) hIMK2.2.1.
rewrite hCost; split; first exact: hIMK2.
by split.
Qed.
End IntrinsicCurveLength.
