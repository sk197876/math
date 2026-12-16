(** OpenAI (2026), Lemma 2.5. Estimate the field on the
    chart before multiplying by the ambient cutoff. *)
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

From CalderonZygmund1952 Require Import PartialProducts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarColumnBound.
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

(** Source for [aer_scalar_field_norm]: blueprint lt:scalar.
    Only one coordinate of the coefficient field is nonzero. *)
Lemma aer_scalar_field_norm x :
  A x -> outer x -> NV (g (psi x)) <= bound.
Proof.
move=> ax ux; have [bd _ _] := @size i x ax ux.
rewrite (aer_scalar_column_product chart M i p ax) inner_normZ.
apply: (le_trans (ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _)
  (aer_test_bound test x) bd)).
rewrite mulrC; apply: (ler_wpM2r (aer_test_constant test)).
by rewrite mulrDl mul1r lerDr mulr_ge0 ?ler0n.
Qed.

(** Source for [aer_scalar_field_direction]: blueprint lt:scalar.
    Differentiate after composition with the parametrisation.
    The two summands correspond to the derivative of the
    scalar test and the derivative of the column. *)
Lemma aer_scalar_field_direction x (F : Hom V V) :
  A x -> outer x -> has_norm_differential NV NV W g (psi x) F ->
  forall v, NV (F (M x v)) <= bound * NV (M x v).
Proof.
move=> ax ux dg v.
have [dp df] := cz_smooth_derivative (aer_test_smooth test).
have [db fb] := (@norm_class_firstP R E V N NV GN GV A col).1
  (aer_scalar_column_class chart cm dc dm i).
have dx := norm_class_one_differential fb ax.
have df' := @norm_differential_restrict R E R^o N abs setT A p x _
  (fun _ _ => I) (norm_differential_interior dx) (df x).
have dz := @norm_differential_scalar_product R E V N NV GN GV A p col x _ _ df' dx.
have into z (az : A z) := (norm_coordinate_backward_membership chart az).2.
have comp := @norm_differential_compose_on R E V V N NV NV GN GV GV A W psi g x _ _
  into (@dm x ax) dg.
have same z (az : A z) := aer_scalar_column_product chart M i p az.
have eq := norm_differential_unique GN GV (norm_differential_domain_agreement GN same comp) dz.
rewrite -(hom_compE F (M x)) eq.
change (NV (dp x v *: col x + p x *: db x v) <= bound * NV (M x v)).
apply: (le_trans (inner_norm_triangle hB _ _)); rewrite (inner_normZ hB _ (col x)) (inner_normZ hB _ (db x v)).
have [_ side deriv] := @size i x ax ux.
have hn := aer_test_constant test.
have high := aer_test_direction test df x v.
have t1 := ler_wpM2r (inner_norm_nonnegative hB (col x)) high.
rewrite -(mulrA (m%:R*H0) (N v) (NV (col x))) in t1.
have first := le_trans t1 (ler_wpM2l (mulr_ge0 (ler0n R m) hn) (side v)).
have second := ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _)
  (aer_test_bound test x) (deriv _ dx v).
apply: (le_trans (lerD first second)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ScalarColumnBound.
