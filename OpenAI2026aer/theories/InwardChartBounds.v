(** OpenAI (2026), Lemma 8.1. Uniform bounds in the coordinate chart. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChartBounds.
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

(** Source for [aer_inward_chart_bounds]: blueprint eq:in:radialfield.
    All bounds refer to the fixed compact patch, hence do not
    depend on either collar width or on the radius. *)
Record aer_inward_chart_bounds (c : R) (L : V -> H1) (P : E -> H0) : Prop := {
  (** Source for [aer_inward_chart_constant]: blueprint in:collar. *)
  aer_inward_chart_constant : 1 <= c;
  (** Source for [aer_inward_chart_vector_field]: blueprint eq:in:radialfield. *)
  aer_inward_chart_vector_field : is_norm_class_one_field NV NV W T L;
  (** Source for [aer_inward_chart_density]: blueprint eq:in:radialfield. *)
  aer_inward_chart_density : is_norm_class_one_field N abs A j P;
  (** Source for [aer_inward_chart_volume_bounds]: blueprint eq:in:radialfield. *)
  aer_inward_chart_volume_bounds : forall x, K x ->
    [ /\ `|j x| <= c, `|(j x)^-1| <= c & forall v, `|P x v| <= c*N v ];
  (** Source for [aer_inward_chart_map_bounds]: blueprint eq:in:radialfield. *)
  aer_inward_chart_map_bounds : forall y, (psi @` K) y -> forall v,
    N (C y v) <= c*NV v /\ NV (L y v) <= c*NV v
}.

(** Source for [aer_inward_chart_uniform]: blueprint eq:in:radialfield.
    The volume factor is positive. Its reciprocal is continuous,
    and the first derivatives of the volume factor, the auxiliary
    vector field and the coordinate map are bounded on compact
    subsets of their domains. *)
Theorem aer_inward_chart_uniform :
  compact K -> K `<=` A -> exists c L P, aer_inward_chart_bounds c L P.
Proof.
move=> ck ka.
have cb := aer_chart_compact_image chart ck ka.
have bw : psi @` K `<=` W.
  by move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (ka x kx)).2.
have ct := @aer_inward_chart_vector R m n S W A phi psi chart C M cm dc dm.
have [L dl] := (@norm_class_firstP R V V NV NV GV GV W T).1 ct.
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have field := @norm_class_one_actual_field R V E NV N GV GN W phi C
  ((@norm_class_firstP R V E NV N GV GN W phi).1 cf) dc.
have cj := @aer_chart_volume_class R m n S W A phi psi chart C M cm dc dm.
have [P dp] := (@norm_class_firstP R E R^o N abs GN GA A j).1 cj.
have nz x (ax : A x) : j x != 0.
  exact (lt0r_neq0 (@aer_chart_volume_positive R m n S W A phi psi chart C M dc dm x ax)).
have ci := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA A _ j
  (fun t => t^-1) 1 nz cj (scalar_reciprocal_norm_class R 1).
have ckn := (inner_norm_compact_topology_iff hA K).1 ck.
have [d [dp0 d0]] := @norm_class_zero_compact_bounded R E R^o N abs GN GA A K j
  ckn ka (norm_class_continuous cj).
have [e [ep e0]] := @norm_class_zero_compact_bounded R E R^o N abs GN GA A K
  (fun x => (j x)^-1) ckn ka (norm_class_continuous ci).
have [t [tp t0]] := aer_inward_compact_derivative GA ck ka dp.
have [l [lp l0]] := aer_inward_compact_derivative GV cb bw dl.
have [z [zp z0]] := aer_inward_compact_derivative GN cb bw field.
pose c := 1+d+e+t+l+z.
have one : 1 <= c by rewrite /c; lra.
exists c,L,P; constructor=> //.
- move=> x kx.
  have d1 : d <= c by rewrite /c; lra.
  have e1 : e <= c by rewrite /c; lra.
  have t1 : t <= c by rewrite /c; lra.
  split; [exact (le_trans (d0 x kx) d1)|exact (le_trans (e0 x kx) e1)|].
  move=> v; exact (le_trans (t0 x kx v) (ler_wpM2r (inner_norm_nonnegative hA v) t1)).
move=> y ky v.
have l1 : l <= c by rewrite /c; lra.
have z1 : z <= c by rewrite /c; lra.
have nn := inner_norm_nonnegative hB v.
exact (conj (le_trans (z0 y ky v) (ler_wpM2r nn z1))
  (le_trans (l0 y ky v) (ler_wpM2r nn l1))).
Qed.
End InwardChartBounds.
