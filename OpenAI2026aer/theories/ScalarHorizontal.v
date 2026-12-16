(** OpenAI (2026), Lemma 2.5. Bound the operator norm
    of the horizontal derivative in Lemma 2.2. *)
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

From OpenAI2026aer Require Import CoordinateTest.

From Federer Require Import InnerNormInequalities NormDifferentialLocal NormDifferentialDirectional.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialProfile ScalarFrame TestDirection.

From Federer Require Import HomSpaceTopology.
From Allard Require Import AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import TangentTensor VariationContinuity ScalarColumnBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarHorizontal.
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
Hypotheses (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation outer := [set x : X | N x < 4].
Local Notation e := (@coordinate_basis R m).
Variables (L s H0 : R) (p : E -> R) (u : 'I_m -> E -> R).
Hypotheses (ln : 0 <= L) (size : aer_scalar_frame_bounds A M L)
  (test : aer_bounded_test p u s H0).
Variable i : 'I_m.
Local Notation col := (aer_scalar_column M i).
Local Notation Y0 := (fun x => p x *: e i).
Local Notation g := (@aer_coordinate_test R m n phi M Y0).
Local Notation bound := ((m%:R+1)*L*H0).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Local Notation opV := (@euclidean_operator_norm R n n).
Local Notation G0 := (@aer_horizontal_test R n m S).

(** Source for [aer_scalar_tangent_norm]: blueprint lt:scalar.
    Orthogonal projection does not increase length. *)
Lemma aer_scalar_tangent_norm y : S y -> forall w, NV (tau y w) <= NV w.
Proof.
move=> sy w.
have pr := @allard_finite_tangent_projector_rank R n m S 2%N y isT surface sy.
exact (allard_projector_nonexpansion (orthogonal_projector_idempotent pr) (orthogonal_projector_symmetric pr) w).1.
Qed.

(** Source for [aer_scalar_horizontal]: blueprint lt:scalar.
    Write the inner projection as a vector in the range of
    the differential of the parametrisation. *)
Lemma aer_scalar_horizontal x (F : V -> Hom V V) :
  A x -> outer x -> has_norm_differential NV NV W g (psi x) (F (psi x)) ->
  opV (G0 F (psi x)) <= bound.
Proof.
move=> ax ux dg.
have sy := (norm_coordinate_backward_membership chart ax).1.
have bn := mulr_ge0 (mulr_ge0 (addr_ge0 (ler0n R m) ler01) ln) (aer_test_constant test).
apply: (@hom_operator_norm_least R V V B B hB hB n _ (@coordinate_basisP R n) _ _ bn)=> w.
have tw := aer_tangent_range surface w sy.
have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm x ax.
rewrite image in tw; have [v _ eq] := tw.
rewrite /aer_horizontal_test !hom_compE.
apply: (le_trans (aer_scalar_tangent_norm sy _)).
apply: (le_trans _ (ler_wpM2l bn (aer_scalar_tangent_norm sy w))).
rewrite -eq.
exact (aer_scalar_field_direction chart cm dc dm size test ax ux dg v).
Qed.
End ScalarHorizontal.
