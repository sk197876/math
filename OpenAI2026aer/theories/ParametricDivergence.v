(** OpenAI (2026), Lemma 2.9. The divergence as a compactly
    supported test for the signed measure in coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ParametricDivergence.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V).
Hypothesis chart : is_norm_coordinate_system GN GT S W A phi psi 2%N.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation patch := (psi @` K).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation Z := (@metric_subset R Y A).
Local Notation p := (set_val : Z -> Y).
Hypotheses (ck : compact K) (ka : K `<=` A).

(** Source for [aer_chart_interior]: blueprint lt:new-chart-tail.
    The parameter domain is a neighbourhood of each point
    of the chosen compact set. *)
Lemma aer_chart_interior y : K y -> nbhs y A.
Proof.
move=> ky.
have [r [rp ball]] :=
  (norm_class_continuous (norm_coordinate_class_backward chart) (@ka y ky)).1.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP y _)).
exists r=> // z yz; rewrite -[z](subrK y) addrC; apply: ball.
by move: yz; rewrite /= inner_metric_distanceE -opprB inner_normN.
Qed.

(** Source for [aer_chart_inclusion]: blueprint lt:gaussian.
    The map on the parameter domain takes values in S. *)
Lemma aer_chart_inclusion : continuous (fun z : Z => (psi (p z) : X)).
Proof.
move=> z.
have cp := @metric_subset_inclusion_continuous R Y A.
have dp := norm_class_continuous (norm_coordinate_class_backward chart).
move=> U hu.
have az : A (p z) := set_valP z.
have hd : nbhs (p z) (psi @^-1` U) :=
  @aer_euclidean_class_continuous R m n A psi (p z) dp az U hu.
exact (@cp z _ hd).
Qed.

Variables (g : V -> V) (D : V -> H).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (field : is_norm_class_one_field N N setT g D)
  (off : forall z, S z -> ~ patch z -> g z = 0).
Local Notation div := (@aer_base_divergence R m n S D).

(** Source for [aer_parametric_divergence]: blueprint lt:gaussian.
    Use zero off the compact set, even where psi could take
    values in the chart again. *)
Definition aer_parametric_divergence (y : Y) :=
  if `[<K y>] then IP (D (psi y)) (tau (psi y)) else 0.

(** Source for [aer_parametric_divergence_off]: blueprint lt:gaussian. *)
Lemma aer_parametric_divergence_off y : ~ K y -> aer_parametric_divergence y = 0.
Proof. by move=> out; rewrite /aer_parametric_divergence; case: asboolP. Qed.

(** Source for [aer_parametric_divergence_on]: blueprint lt:gaussian.
    The tangential derivative vanishes away from the support. *)
Lemma aer_parametric_divergence_on y :
  A y -> aer_parametric_divergence y = IP (D (psi y)) (tau (psi y)).
Proof.
move=> ay; rewrite /aer_parametric_divergence; case: asboolP=> // nk.
have out : ~ patch (psi y).
  move=> [z kz eqn]; apply: nk.
  by rewrite -(norm_coordinate_cancel chart ay) -eqn (norm_coordinate_cancel chart (@ka z kz)).
have cp := aer_chart_compact_image chart ck ka.
have zero := @aer_base_divergence_off R m n S patch g D surface cp field off (psi y) out.
by rewrite /aer_base_divergence (asboolT (norm_coordinate_backward_membership chart ay).1) in zero.
Qed.
(** Source for [aer_parametric_divergence_test]: blueprint lt:gaussian.
    The projected derivative is continuous along the reference. *)
Theorem aer_parametric_divergence_test : probe aer_parametric_divergence.
Proof.
apply: (@aer_chart_test_extension R Y A K _ ck aer_chart_interior _
  aer_parametric_divergence_off).
have into (z : Z) := (norm_coordinate_backward_membership chart
  (set_valP z : A (p z))).1.
have eqn : (fun z : Z => (aer_parametric_divergence (p z) : line)) =
    (fun z : Z => (IP (D (psi (p z))) (tau (psi (p z))) : line)).
  by apply: funext=> z; exact (aer_parametric_divergence_on (set_valP z)).
rewrite eqn.
exact (@aer_divergence_continuous R n m S g D surface field
  [the topologicalType of Z] (fun z : Z => psi (p z)) aer_chart_inclusion into).
Qed.

(** Source for [aer_parametric_divergence_lift]: blueprint
    eq:st:scaled-daniell. Return to the ambient divergence. *)
Theorem aer_parametric_divergence_lift :
  aer_chart_lift phi psi K aer_parametric_divergence = div.
Proof.
apply: funext=> z; case: (pselect (patch z))=> pz.
- rewrite (aer_chart_lift_on _ _ pz); move: pz=> [y ky <-].
  have ay := @ka _ ky.
  by rewrite (norm_coordinate_cancel chart ay) (aer_parametric_divergence_on ay)
    /aer_base_divergence (asboolT (norm_coordinate_backward_membership chart ay).1).
rewrite (aer_chart_lift_off _ _ pz).
exact (esym (@aer_base_divergence_off R m n S patch g D surface
  (aer_chart_compact_image chart ck ka) field off z pz)).
Qed.
End ParametricDivergence.
