(** OpenAI (2026), Lemma 8.1. Uniform metric bounds for the dilated cells. *)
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
  FieldLocalisation CoordinateGradient TangentTensor InwardCompactBounds InwardChartTrace.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext EuclideanClosedSupportTubeNorm.

From OpenAI2026aer Require Import InwardChartBounds DilationMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardMetric.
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

Variable K : set X.
Local Notation e := (@coordinate_basis R m).


(** Source for [aer_inward_metric_derivatives]: blueprint eq:st:chart-bound.
    Bound the chart differential and its first derivative on
    the fixed compact patch. In the estimate for the second
    derivative, multiplication by a working radius at most one
    preserves the bound. *)
Lemma aer_inward_metric_derivatives :
  compact K -> K `<=` A -> exists c : R,
    [ /\ 0 < c, forall x, K x -> forall v, NV (M x v) <= c*N v &
      forall x, K x -> forall D, has_norm_differential N ON A M x D ->
        forall v i, NV (D v (e i)) <= c*N v ].
Proof.
move=> ck ka.
have back := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have db := @norm_class_one_actual_field R E V N NV GN GV A psi M
  ((@norm_class_firstP R E V N NV GN GV A psi).1 back) dm.
have [D dD] := (@norm_class_firstP R E H N ON GN GO A M).1 cm.
have [a [ap first]] := aer_inward_compact_derivative GV ck ka db.
have [b [bp second]] := aer_inward_compact_derivative GO ck ka dD.
have unit i : N (e i) = 1.
  by apply: inner_norm_value; [exact: ler01|rewrite (@coordinate_basis_orthonormal R m) eqxx /= expr1n].
exists (a+b); split; first exact (addr_gt0 ap bp).
- move=> x kx v.
  by apply: (le_trans (first x kx v)); apply: (ler_wpM2r (inner_norm_nonnegative hA v)); rewrite lerDl ltW.
move=> x kx D1 at0 v i.
have eqn := norm_differential_unique GN GO at0 (norm_class_one_differential dD (ka _ kx)).
have le := norm_operator_bound (op m n (D x v)) (e i).
rewrite unit mulr1 in le.
rewrite eqn.
apply: (le_trans (le_trans le (second x kx v))).
by apply: (ler_wpM2r (inner_norm_nonnegative hA v)); rewrite lerDr ltW.
Qed.

(** Source for [aer_inward_base_metric]: blueprint eq:in:localscalar.
    Choose the two constants of the scalar theorem before
    shrinking the working radius. A left inverse of the chart
    differential gives the lower metric bound. *)
Theorem aer_inward_base_metric :
  compact K -> K `<=` A -> exists A0 L0 : R,
    [ /\ 1 <= A0, 1 <= L0 &
      forall r, r <= 1 -> aer_base_metric_bounds A M K r A0 L0 ].
Proof.
move=> ck ka.
have [a [L [D0 bounds]]] := @aer_inward_chart_uniform R m n S W A phi psi chart
  C M cm dc dm K ck ka.
have a1 := aer_inward_chart_constant bounds.
have ap := lt_le_trans ltr01 a1.
have [b [bp first second]] := aer_inward_metric_derivatives ck ka.
have al : a <= a+b by rewrite lerDl ltW.
have bl : b <= a+b by rewrite lerDr ltW.
exists a,(a+b); split=> //; first exact (le_trans a1 al).
move=> r rs; constructor.
- move=> x kx.
  have jp := aer_chart_volume_positive chart dc dm (ka _ kx).
  have ip : 0 < (j x)^-1 by rewrite invr_gt0.
  have [hi lo _] := aer_inward_chart_volume_bounds bounds kx.
  rewrite (gtr0_norm jp) in hi.
  rewrite (gtr0_norm ip) in lo.
  apply/andP; split=> //.
  by rewrite -[j x]invrK (lef_pV2 ap ip).
- move=> x kx v.
  have img : (psi @` K) (psi x) by exists x.
  have [inv _ _] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm x (ka _ kx).
  have le := (aer_inward_chart_map_bounds bounds img (M x v)).1.
  rewrite inv in le.
  exact (le_trans le (ler_wpM2r (inner_norm_nonnegative hB _) al)).
- move=> x kx i.
  have unit : N (e i) = 1.
    by apply: inner_norm_value; [exact: ler01|rewrite (@coordinate_basis_orthonormal R m) eqxx /= expr1n].
  by have le := first x kx (e i); rewrite unit mulr1 in le; exact (le_trans le bl).
- move=> x kx D dD v i.
  apply: (le_trans (ler_piMl (inner_norm_nonnegative hB _) rs)).
  exact (le_trans (second x kx D dD v i) (ler_wpM2r (inner_norm_nonnegative hA v) bl)).
move=> x kx D dD v.
have dj := aer_inward_chart_density bounds.
have eqn := norm_differential_unique GN GA dD (norm_class_one_differential dj (ka _ kx)).
have [_ _ grad] := aer_inward_chart_volume_bounds bounds kx.
rewrite eqn; apply: (le_trans (ler_piMl (normr_ge0 _) rs)).
exact (le_trans (grad v) (ler_wpM2r (inner_norm_nonnegative hA v) al)).
Qed.
End InwardMetric.
