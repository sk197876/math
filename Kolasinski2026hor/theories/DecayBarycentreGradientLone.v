(** Kolasiński, Lemma 9.19, equation (LGg).
    Finite squared gradient error on the test ball gives the
    integrability needed to form the two linearised actions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormDifferential Hom HilbertFormCompactness RealMetricBackground NormMetricScaleContinuity
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  RestrictedIntegralIdentity EllipticSystemForms SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP
  TotalLoneSummability FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability
  MeasurableFunctionUP MeasurableTotalBasic MeasurableGraphEquivalence MeasurableRealEmbedding
  PartialFunctionBasic ExtendedRealOrderTopology BorelFunctionBasic WhitneyFormBridge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayBarycentreGradientLone.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation W := (inner_metric_space IP).
Local Notation NH := (inner_norm IP).
Local Notation T := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U : set X) (D : X -> W) (volume energy : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation f x := (NH (D x)).

Theorem mk2_9_19_gradient_lone_of_square :
  measure_measurable Leb U -> mu setT=volume%:E ->
  is_measure_measurable_function mu (partial_function_total D) ->
  is_elliptic_gradient_square U D energy -> total_scalar_lp mu (1:R)%:E (fun x => f x).
Proof.
move=> measured_U area measured_D square.
have continuous_N : continuous (fun z : W => (NH z : T)).
  apply: (@metric_fixed_lipschitz_continuous R W T _ 1 ler01)=> z w.
  change (`|NH z-NH w| <= 1*NH (z-w)).
  by rewrite mul1r; exact: inner_norm_reverse_triangle.
have measured_N := @measurable_total_borel_postcomposition R X W T mu measure_mu D _ measured_D
  (continuous_borel_function continuous_N).
have extended := @measurable_total_real_embedding R X mu measure_mu _ measured_N.
have measured_f : is_measure_measurable_function mu (real_total_integrand (fun x => f x)).
  apply: (measurable_function_graph_equivalent _ extended)=> x z.
  by rewrite real_total_integrand_graph.
have int_square := (@restricted_integral_zero_extension_iff R X Leb measure_Leb U _ _ measured_U).2 square.
have int_one : is_measure_integral mu (real_total_integrand (fun _ : X => 1)) volume%:E.
  have hi := @finite_measure_constant_integral R X mu measure_mu volume 1 area.
  rewrite mul1r in hi.
  by apply: (measure_integral_graph_equivalent _ hi)=> x z; rewrite real_total_integrand_graph.
have majorant := @real_total_integral_add R X mu measure_mu _ _ energy volume int_square int_one.
have point x : `|f x| <= f x^+2+1.
  have f0 := inner_norm_nonnegative IP (D x).
  rewrite (ger0_norm f0).
  have relation : f x+(f x-1)^+2+f x=f x^+2+1 by ring.
  have lower : f x <= f x+(f x-1)^+2 by rewrite lerDl sqr_ge0.
  by have := lerD lower f0; rewrite addr0 relation.
have [a [integral _]] := @real_total_dominated_integral R X mu measure_mu _ _ _ measured_f majorant point.
by apply: (@summable_real_total_lone R X mu measure_mu); exists a.
Qed.

End DecayBarycentreGradientLone.
