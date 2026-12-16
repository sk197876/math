(** OpenAI (2026), Lemma 8.1. The field on the closed chart ball. *)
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
  FieldLocalisation CoordinateGradient TangentTensor InwardCompactBounds InwardChartTrace InwardChartBounds
  InwardPoint InwardChartRadius InwardMultiplier InwardGradient InwardRank InwardDecomposition
  InwardCollarDepth InwardCutoffProfile MeanCutoff RadialKernel RadialWeights
  ScalarHorizontal BaseDistance VariationContinuity ChartLocal.
From Federer Require Import HomOperatorNorm HomNormBound.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext EuclideanClosedSupportTubeNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChartPatch.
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
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypothesis dist : @aer_base_distance R n U m S W s rho u.
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation frac := (@aer_inward_fraction R m).
Hypotheses (normal : @aer_inward_normal R m n A psi rho)
  (surface : @is_euclidean_submanifold R n m 2 S).
Variables (K : set X) (c : R) (L : V -> H1) (J0 : E -> H0).
Hypotheses (ka : K `<=` A)
  (bounds : @aer_inward_chart_bounds R m n W A phi psi C M K c L J0).
Variables (f df : R -> R) (M0 : R).
Hypothesis profile : aer_inward_profile f df M0.
Variables (p : nat) (r h d : R) (a : V -> R).
Hypotheses (pp : (0 < p)%N) (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1)
  (dp : 0 < d) (unit : aer_inward_unit r (fun x => a (psi x))).
Variables (F : E -> R) (P : E -> H0).
Hypothesis solution : @aer_inward_solution R m f p r h d (fun x => j x*a (psi x)) F P.
Local Notation thin y := (aer_inward_thin p r h f (s y)).
Local Notation weight y := (aer_phi p r (s y)).
Local Notation bulk y := (aer_inward_bulk p r h f (s y)).


(** Source for [aer_inward_chart_source]: blueprint eq:in:thinmass.
    On the outer sphere the weight vanishes. No value of the
    multiplier there is needed in the estimate. *)
Lemma aer_inward_chart_source (x : E) :
  A x -> `|a (psi x)*thin (psi x)| <= thin (psi x).
Proof.
move=> ax.
have sq := aer_inward_chart_square chart dist normal ax.
rewrite sq.
case: (ltP (N x^+2) (r^+2))=> inside; last first.
  by rewrite /aer_inward_thin (aer_phi_outside pp rp inside) !mulr0 normr0.
have [G [_ bound]] := unit.
have cut := aer_inward_profile_cut profile.
have tn := (andP (@aer_inward_split_bounds R p r h f
  (aer_mean_range cut) _ (sqr_ge0 (N x))).1).1.
rewrite normrM (ger0_norm tn).
exact (ler_piMl tn (bound x inside).1).
Qed.

(** Source for [aer_inward_chart_size]: blueprint eq:in:radialfield.
    On the closed ball the auxiliary radial vector has norm
    bounded by a constant times the radius. *)
Lemma aer_inward_chart_size (x : E) :
  K x -> N x^+2 <= r^+2 -> NV (T (psi x)) <= c*r.
Proof.
move=> kx high.
have ax := @ka _ kx.
have [sy wy] := norm_coordinate_backward_membership chart ax.
have [_ inv _] := aer_inward_chart_volume_bounds bounds kx.
rewrite (aer_inward_chart_direction chart dc dm dist normal ax).
have le : N x <= r by rewrite -(ler_sqr (inner_norm_nonnegative hA _) (ltW rp)).
have un : NV (u (psi x)) <= 1.
  by case: (aer_distance_unit dist sy wy)=> [[_ ->]|[_ ->]]; rewrite ?inner_norm0 ?ler01.
rewrite inner_normZ; apply: (le_trans (ler_piMr (normr_ge0 _) un)).
rewrite normrM (ger0_norm (inner_norm_nonnegative hA _)) (mulrC (N x)).
exact (ler_pM (normr_ge0 _) (inner_norm_nonnegative hA _) inv le).
Qed.

(** Source for [aer_inward_chart_estimate]: blueprint eq:in:radialfield
    and eq:in:thinmass. Combine the two terms in the derivative
    of the chart field and divide its weighted divergence by the
    volume density. *)
Theorem aer_inward_chart_estimate (Z : V -> V) (D : V -> H1) (x : E) :
  K x -> N x^+2 <= r^+2 ->
  Z (psi x) = F x *: T (psi x) ->
  (forall v, D (psi x) v =
    P x (C (psi x) v) *: T (psi x) + F x *: L (psi x) v) ->
  IP (D (psi x)) (tau (psi x)) = (m%:R * F x + P x x) / j x ->
  @aer_inward_at R m n S s rho u p r h f a Z D (aer_inward_bound c d) (psi x).
Proof.
move=> kx high rep deriv trace.
have ax := @ka _ kx.
have [sy wy] := norm_coordinate_backward_membership chart ax.
have patch : (psi @` K) (psi x) by exists x.
have sq := aer_inward_chart_square chart dist normal ax.
have cn := le_trans ler01 (aer_inward_chart_constant bounds).
have sn : 0 <= s (psi x) by rewrite sq sqr_ge0.
have cut := aer_inward_profile_cut profile.
have [wt bb] := @aer_inward_split_bounds R p r h f (aer_mean_range cut) _ sn.
have [bn _] := andP bb.
have [tn tw] := andP wt.
have wn := le_trans tn tw.
have hs : h^+2 <= 1.
  have one : h <= 1 by move: small; lra.
  exact (exprn_ile1 2 (ltW hp) one).
have un : NV (u (psi x)) <= 1.
  by case: (aer_distance_unit dist sy wy)=> [[_ ->]|[_ ->]]; rewrite ?inner_norm0 ?ler01.
pose b := a (psi x)*thin (psi x).
have [D1 radial] := aer_inward_rank_map b (u (psi x)).
pose B1 w := frac x w * (j x*a (psi x)*thin (psi x)).
have principal v : B1 (C (psi x) (tau (psi x) v)) *: T (psi x) = D1 v.
  rewrite radial.
  exact (@aer_inward_chart_principal R m n S W A phi psi chart C M dc dm U s rho u dist
    normal surface x v (a (psi x)) (thin (psi x)) ax).
have fixed v : tau (psi x) (D1 v) = D1 v.
  by rewrite radial (linZ (hom_linear _)) (aer_distance_tangent dist sy wy).
pose q := d*h^+2*weight (psi x).
have qn : 0 <= q := mulr_ge0 (mulr_ge0 (ltW dp) (sqr_ge0 _)) wn.
have value : `|F x| <= q by rewrite /q sq; exact (aer_inward_solution_value solution x).
have grad v : `|P x v - B1 v| <= q/r*N v.
  by rewrite /q /B1 sq; exact (aer_inward_solution_gradient solution x v).
have [size rest] := @aer_inward_rank_error R m n c r q (F x) (T (psi x))
  (C (psi x)) (tau (psi x)) (D (psi x)) (L (psi x)) D1 (P x) B1 cn rp qn
  (aer_scalar_tangent_norm surface sy) (aer_inward_chart_map_bounds bounds patch)
  (aer_inward_chart_size kx high) deriv value grad principal fixed.
rewrite -rep in size.
apply: (@aer_inward_at_combine R m n S s rho u p r h f a Z D (psi x) c d b D1 cn
  (ltW dp) rp hp hs wt bn un (aer_inward_chart_source ax) radial size rest).
- rewrite /aer_base_divergence (asboolT sy) trace.
  have jp := aer_chart_volume_positive chart dc dm ax.
  have [_ inv _] := aer_inward_chart_volume_bounds bounds kx.
  have err := aer_inward_solution_error solution x.
  rewrite -sq in err.
  exact (@aer_inward_divide R n s p r h f _ _ _ _ _ (psi x) jp inv err).
rewrite /aer_base_divergence (asboolT sy) trace sq (aer_inward_chart_distance normal ax).
move=> ne.
have edge := aer_inward_solution_edge solution.
apply: (edge x)=> eqn.
apply: ne; rewrite eqn.
have jp := aer_chart_volume_positive chart dc dm ax.
by rewrite -(mulrA (j x)) (mulrC (j x)) mulfK ?gt_eqF.
Qed.
End InwardChartPatch.
