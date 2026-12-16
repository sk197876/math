(** OpenAI (2026), Lemma 8.1. The ambient field and its coordinate divergence. *)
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
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor GaussianTrace.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChartTrace.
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
Local Notation j := (fun x => J (M x)).
Local Notation T := (@aer_coordinate_test R m n phi M (fun x => x)).
Local Notation H0 := (Hom E R^o).
Local Notation H1 := (Hom V V).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation Tan y := (norm_tangent_cone NV S y).



(** Source for [aer_inward_chart_identity]: blueprint eq:in:radialfield.
    The coordinate vector field x has constant differential. *)
Lemma aer_inward_chart_identity : norm_class GN GN A (fun x => x) 1%N.
Proof.
have inside x (ax : A x) := (norm_class_continuous cm ax).1.
have bd : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
exact (@norm_class_linear R E E N N GN GN A Id 1 inside bd).
Qed.

(** Source for [aer_inward_chart_vector]: blueprint eq:in:radialfield.
    Divide the coordinate vector field by the volume density
    and express the result as an ambient vector. *)
Lemma aer_inward_chart_vector : norm_class GV GV W T 1%N.
Proof.
exact (@aer_coordinate_test_class R m n S W A phi psi chart C M cm dc dm _
  aer_inward_chart_identity).
Qed.

Variables (F : E -> R) (P : E -> H0).
Hypothesis coeff : is_norm_class_one_field N abs setT F P.
Local Notation U := (fun x => F x *: x).
Local Notation Z := (@aer_coordinate_test R m n phi M U).

(** Source for [aer_inward_chart_coefficients]: blueprint eq:in:radialfield.
    In weighted coordinates the field has coefficient F in
    the direction of the radius vector. *)
Lemma aer_inward_chart_coefficients : norm_class GN GN A U 1%N.
Proof.
have inside x (ax : A x) := (norm_class_continuous cm ax).1.
have cf := (@norm_class_firstP R E R^o N abs GN GA setT F).2 (ex_intro _ _ coeff).
have cfA := norm_class_open_restriction (fun x (_ : A x) => I) inside cf.
exact (@norm_class_scalar_product R E E N N GN GN A F _ 1 cfA aer_inward_chart_identity).
Qed.

(** Source for [aer_inward_chart_trace]: blueprint eq:in:thinmass.
    The weighted divergence is the radial derivative plus m
    times the scalar coefficient. *)
Lemma aer_inward_chart_trace (x : E) (D : H1) :
  @is_euclidean_submanifold R n m 2 S -> A x ->
  has_norm_differential NV NV W Z (psi x) D ->
  IP D (tau (psi x)) = (m%:R * F x + P x x) / j x.
Proof.
move=> surface ax dz.
have inside := (norm_class_continuous cm ax).1.
have df := @norm_differential_restrict R E R^o N abs setT A F x (P x)
  (fun _ _ => I) inside (norm_class_one_differential coeff I).
have bd : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have di := norm_differential_linear GN GN inside bd.
have [L [dl trace]] := @simon_7_1_weighted_coordinate_differential R m A F
  (fun x => x) x (P x) Id df di.
have dim : tr Id = m%:R.
  rewrite (bool_irrelevance (euclidean_two_nonzero R) (AllardHomInnerProduct.real_two_nonzero R)).
  exact (@aer_base_dimension_trace R m).
have formula := @aer_coordinate_test_divergence R m n S W A phi psi chart C M cm dc dm
  U aer_inward_chart_coefficients x D L surface ax dz dl.
by rewrite formula trace dim addrC (mulrC (F x) m%:R).
Qed.

(** Source for [aer_inward_chart_value]: blueprint eq:in:radialfield.
    Factor the coefficient out of the ambient field. *)
Lemma aer_inward_chart_value y : Z y = F (phi y) *: T y.
Proof.
by rewrite /aer_coordinate_test !(linZ (hom_linear _)) !scalerA mulrC.
Qed.

(** Source for [aer_inward_chart_product]: blueprint eq:in:radialfield.
    Only the differential of the scalar coefficient contains a
    term of the order of the thin weight. *)
Lemma aer_inward_chart_product y (D L : H1) :
  W y -> has_norm_differential NV NV W Z y D ->
  has_norm_differential NV NV W T y L ->
  forall v, D v = P (phi y) (C y v) *: T y + F (phi y) *: L v.
Proof.
move=> wy dz dt v.
have df := @norm_differential_compose_on R V E R^o NV N abs GV GN GA W setT
  phi F y (C y) (P (phi y)) (fun _ _ => I) (@dc _ wy)
  (norm_class_one_differential coeff I).
have rule := norm_differential_scalar_product GV GV df dt.
have same z (_ : W z) : F (phi z)*:T z = Z z := esym (aer_inward_chart_value z).
have actual := @norm_differential_domain_agreement R V V NV NV GV W
  (fun z => F (phi z)*:T z) Z y _ same rule.
rewrite (norm_differential_unique GV GV dz actual).
by rewrite /scalar_vector_product_linear_term (linD (hom_eval_linear _))
  hom_compE (linZ (hom_eval_linear _)) hom_compE.
Qed.

(** Source for [aer_inward_chart_extension]: blueprint eq:in:radialfield.
    Extend the vector field from the chart while preserving
    its differential on the chosen compact patch. *)
Theorem aer_inward_chart_extension (K : set X) (L : V -> H1) :
  @is_euclidean_submanifold R n m 2 S -> open W ->
  compact K -> K `<=` A -> (forall x, A x -> ~ K x -> F x = 0) ->
  is_norm_class_one_field NV NV W T L ->
  exists (Y0 : V -> V) (D : V -> H1),
    [ /\ is_norm_class_one_field NV NV setT Y0 D,
      forall y, S y -> ~ (psi @` K) y -> Y0 y = 0,
      forall y, S y -> Tan y (Y0 y),
      forall y, (psi @` K) y -> Y0 y = F (phi y) *: T y /\
        forall v, D y v = P (phi y) (C y v) *: T y + F (phi y) *: L y v &
      forall x, K x -> IP (D (psi x)) (tau (psi x)) = (m%:R * F x + P x x) / j x ].
Proof.
move=> surface ow ck ka off dl.
have cb := aer_chart_compact_image chart ck ka.
have bw : psi @` K `<=` W.
  by move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (ka x kx)).2.
have cz := aer_coordinate_test_class chart cm dc dm aer_inward_chart_coefficients.
have [D0 dz] := (@norm_class_firstP R V V NV NV GV GV W Z).1 cz.
have outside : forall y, S y -> W y -> ~ (psi @` K) y -> Z y = 0.
  apply: (@aer_coordinate_test_support R m n S W A phi psi chart M U K).
  by move=> x ax nx; rewrite (off x ax nx) scale0r.
have [Y0 [D [dy agree zero]]] := aer_field_localisation ow cb bw dz outside.
exists Y0,D; split=> //.
- move=> y sy; case: (pselect ((psi @` K) y))=> ky.
  + rewrite (agree y ky).1; move: ky=> [x kx <-].
    exact (aer_coordinate_test_tangent chart dc dm U (ka x kx)).
  rewrite (zero y sy ky).
  have z := aer_tangent_range surface (0 : V) sy.
  by rewrite (lin0 (hom_linear (tau y))) in z.
- move=> y ky; have [eq ed] := agree y ky.
  rewrite eq ed; split; first exact (aer_inward_chart_value y).
  have wy := bw y ky.
  exact (aer_inward_chart_product wy (norm_class_one_differential dz wy)
    (norm_class_one_differential dl wy)).
move=> x kx; have ky : (psi @` K) (psi x) by exists x.
rewrite (agree _ ky).2.
exact (aer_inward_chart_trace surface (ka x kx) (norm_class_one_differential dz (bw _ ky))).
Qed.
End InwardChartTrace.
