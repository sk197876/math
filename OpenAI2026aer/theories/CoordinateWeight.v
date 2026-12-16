(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Push the weight on a compact part of a chart to the parameter space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace.

From Federer Require Import NormMetric NormClassOneDirectionalField SmoothCompactSet
  NormClassZeroTopology InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm
  NormBoundedLinearTopology MetricSubsetBackground RealMetricBackground
  EuclideanDistributionMeasureContext ScalarClassZeroMeasurable.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import CoordinateTest.

From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureSupport MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP
  PartialFunctionUP MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  RealSubsetIntegralGraph TopologicalBorel.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardBesicovitchMeasures.
From OpenAI2026aer Require Import ContainedWeight RealIntegrals CoordinateGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section CoordinateWeight.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cc : norm_class GV GI W C 1%N) (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation AX := (real_norm_metric_space GN).
Local Notation AY := (real_norm_metric_space GV).
Local Notation gradient := (@elliptic_scalar_gradient R m setT).
Local Notation line := (real_line_metric R).
Variable U : set Y.
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable nu : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U nu).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold nu)
  (ow : open W) (wu : W `<=` U) (sub : W `&` measure_support mu `<=` S)
  (stationary : @allard_local_total_first_variation R n m U nu U = 0%E).
Variable P : set X.
Hypotheses (cp : compact P) (pa : P `<=` A).
Local Notation D := (psi @` P).
Local Notation rho := (measure_pushforward (phi : Y -> X) (measure_restrict mu D)).

(** Source for [aer_chart_weight_stationarity]: blueprint
    ce:constancy, first display. The factor w agrees with the reciprocal
    of the volume factor on the compact set P. *)
Theorem aer_chart_weight_stationarity (w : E -> R) (K : set AX)
    (f : E -> R^o) (v : E) :
  (forall x, P x -> w x = (a x)^-1) ->
  compact K -> K `<=` P -> norm_class_all_orders GN GA setT f ->
  (forall x, ~ K x -> f x = 0) ->
  is_measure_integral rho (real_total_integrand (fun x => gradient f x v * w x)) 0%E.
Proof.
move=> weight ck kp cf off.
have ka := subset_trans kp pa.
have [g [F [dg gv trace]]] := @aer_coordinate_gradient_test R m n S W A phi psi chart
  C M cm dc dm K f ck cf off v surface.
have [_ vanish _] := @aer_coordinate_gradient R m K f ck cf off v.
have compactK := aer_chart_compact_image chart ((inner_norm_compact_topology_iff hA K).2 ck) ka.
have kw : psi @` K `<=` W.
  by move=> _ [x kx <-]; exact: (norm_coordinate_backward_membership chart (ka x kx)).2.
pose b y := gradient f (phi y) v * w (phi y).
pose h y := if `[<D y>] then b y else 0.
have onD y (dy : D y) : h y = b y by rewrite /h (asboolT dy).
have offD y (dy : ~ D y) : h y = 0 by rewrite /h (asboolF dy).
have eqn y (sy : S y) (wy : W y) : h y = IP (F y) (tau y).
  rewrite (trace _ sy wy).
  case: (pselect (P (phi y)))=> p.
  - have dy : D y by exists (phi y)=> //; exact: (norm_coordinate_base_inverse chart sy wy).
    by rewrite (onD _ dy) /b (weight _ p).
  have notD : ~ D y.
    move=> [x px xy]; apply: p.
    by rewrite -xy (norm_coordinate_cancel chart (@pa _ px)).
  by rewrite (offD _ notD) (vanish _ (fun k => p (kp _ k))) mul0r.
have zero y (out : ~ W y) : h y = 0.
  apply: offD=> -[x px xy]; apply: out.
  by rewrite -xy; exact: (norm_coordinate_backward_membership chart (@pa _ px)).2.
have test := aer_contained_stationarity surface mn ou integral ow wu sub stationary compactK
  kw dg gv eqn zero.
have mm := allard_local_weight_is_measure integral.1.
have cd := aer_chart_compact_image chart cp pa.
have md := allard_local_weight_borel_measurable integral.1
  (closed_borel_set (compact_closed (@metric_hausdorff R Y) cd)).
apply: (@aer_real_pushforward R Y (measure_restrict mu D) (measure_restrict_is_measure mm D)
  X phi _ 0).
apply: (@restricted_integral_zero_extension_iff R Y mu mm D (real_total_integrand b) 0%E md).2.
exact: ((@real_subset_integral_total R Y mu D b h _ onD offD).2 test).
Qed.
End CoordinateWeight.
