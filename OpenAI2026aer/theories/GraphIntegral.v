(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    The integral in a chart of constant positive multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormRegularity NormRegularityOperations
  NormDifferentialUP NormCoordinateSystemUP EuclideanLinearJacobian.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureScaleIntegral RestrictedIntegralIdentity RealSubsetIntegralGraph
  SummableRealFunctionUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  PartialZeroExtension PartialFunctionUP MeasureSupport BorelRegularMeasureUP TopologicalBorel
  HausdorffMeasure HausdorffClosedCoverAgreement EuclideanLebesgueDimensions
  EuclideanLebesgueCompactInner EuclideanJacobianMeasurable.
From Simon1983 Require Import ChartAreaPullback.
From OpenAI2026aer Require Import ChartIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphIntegral.
Variable R : realType.

(** Source for [aer_patch_integral]: blueprint ce:constancy,
    last paragraph. Divide out the constant multiplicity on the
    compact support of a variation. *)
Lemma aer_patch_integral (Y : choiceType) (mu nu : set Y -> \bar R)
    (K : set Y) (c : R) (u v : Y -> R) :
  is_measure mu -> is_measure nu -> measure_measurable mu K ->
  measure_measurable nu K -> 0 < c ->
  (forall Z, Z `<=` K -> mu Z = (c%:E * nu Z)%E) ->
  (forall y, K y -> u y = v y) -> (forall y, ~ K y -> u y = 0) ->
  is_measure_integral mu (real_total_integrand u) 0%E ->
  is_measure_subset_integral nu K (real_total_integrand v) 0%E.
Proof.
move=> mm mn mk nk cp same onK offK test.
have red := (@real_subset_integral_total R Y mu K v u _ onK offK).2 test.
have loc := (@restricted_integral_zero_extension_iff R Y mu mm K _ 0%E mk).2 red.
have scale : measure_restrict mu K = measure_scale c (measure_restrict nu K).
  by apply: funext=> Z; exact: same _ (@subIsetl _ _ _).
apply: (@restricted_integral_zero_extension_iff R Y nu mn K _ 0%E nk).1.
have pos : 0 < c^-1 by rewrite invr_gt0.
have div := @measure_scale_integral R Y _ (measure_restrict_is_measure mm K) c^-1
  pos _ _ loc.
by rewrite scale measure_scale_inverse // mule0 in div.
Qed.

Variables m n : nat.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (X n) m).

(** Source for [aer_graph_integral]: blueprint ce:constancy,
    chart area formula. The integrand in the parameter domain
    vanishes off the compact set K. *)
Theorem aer_graph_integral (S W : set (X n)) (A K : set (X m))
    (p : E n -> E m) (psi : E m -> E n) (M : E m -> Hom (E m) (E n))
    (u : X n -> R) (v : X m -> R) :
  is_norm_coordinate_system (GN n) (GN m) S W A p psi 2%N ->
  compact K -> K `<=` A ->
  (forall x, A x -> has_norm_differential (N m) (N n) A psi x (M x)) ->
  (forall x, A x -> u (psi x) * J (M x) = v x) ->
  (forall x, A x -> ~ K x -> v x = 0) ->
  is_measure_subset_integral H (psi @` K) (real_total_integrand u) 0%E ->
  is_measure_subset_integral L A (real_total_integrand v) 0%E.
Proof.
move=> chart ck ka dm identity off zero.
have cp := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have [F [lip agree jac]] := @aer_chart_lipschitz_representative R m n A K psi M cp dm ck ka.
have inj x y (kx : K x) (ky : K y) : F x = F y -> x = y.
  rewrite (agree x kx) (agree y ky)=> eqn.
  by rewrite -(norm_coordinate_cancel chart (ka x kx)) eqn (norm_coordinate_cancel chart (ka y ky)).
have image : psi @` K = F @` K.
  apply/seteqP; split=> _ [x kx <-]; exists x=> //; by rewrite agree.
rewrite image in zero.
have mk : measure_measurable L K.
  exact: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m)
    (euclidean_lebesgue_borel_regular R m) (closed_borel_set
      (compact_closed (@metric_hausdorff R (X m)) ck))).
have eqn := (@simon_7_1_chart_area_pullback R m n F K (fun x => J (M x)) u 0%E
  lip mk inj jac).1 zero.
apply: (@measure_integral_graph_equivalent R (X m) L _ _ 0%E _ eqn)=> x y.
case: (pselect (K x))=> kx.
- have ax := ka _ kx.
  by rewrite (partial_function_zero_extension_on _ _ _ kx)
    (partial_function_zero_extension_on _ _ _ ax) !real_total_integrand_graph
    (agree x kx) (identity _ ax).
rewrite (partial_function_zero_extension_off _ _ _ kx).
case: (pselect (A x))=> ax.
- by rewrite (partial_function_zero_extension_on _ _ _ ax) real_total_integrand_graph (off x ax kx).
by rewrite (partial_function_zero_extension_off _ _ _ ax).
Qed.
End GraphIntegral.
