(** OpenAI (2026), Lemma 2.9. The errors in the trace and
    in the contraction with the tilt have different weights. *)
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
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalContraction.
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
Local Notation orth := (@coordinate_basis_orthonormal R n).
Local Notation e := (@coordinate_basis R n).

(** Source for [aer_ambient_trace_bound]: blueprint lt:gaussian.
    The ambient dimension suffices in the trace estimate. *)
Lemma aer_ambient_trace_bound (Z : H) :
  `|Tr Z| <= n%:R * ON Z.
Proof.
have num : \sum_(i < n) (1 : R) = n%:R by rewrite sumr_const card_ord.
rewrite (trace_orthonormal hB basis basis orth) -num mulr_suml.
apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
have unit : N (e i) = 1.
  by apply: inner_norm_value; [exact: ler01 | rewrite orth eqxx /= expr1n].
apply: (le_trans (inner_cauchy hB _ _)).
have le := hom_operator_norm_bound hB hB basis Z (e i).
by rewrite unit mulr1 in le; rewrite unit mulr1 mul1r.
Qed.

Variables (Q : G) (E : J) (F : Hom V T).
Hypothesis frame : aer_horizontal_frame Q E F.
Local Notation lift := (aer_horizontal_transport E F).
Local Notation Y0 := (aer_tangent_block Q).
Variables (Z : H) (D : Hom T T) (a : R).
Hypothesis bound : ON (Y0 Z - lift D) <= a.

(** Source for [aer_horizontal_divergence_error]: blueprint
    eq:lt:gaussian-curved, after subtraction of the reference. *)
Lemma aer_horizontal_divergence_error :
  `|IP Z (P Q) - tr D| <= n%:R * a.
Proof.
rewrite -(aer_tangent_block_trace Q) -(aer_horizontal_transport_trace frame D) -linearB.
exact (le_trans (aer_ambient_trace_bound _) (ler_wpM2l (ler0n R n) bound)).
Qed.

(** Source for [aer_horizontal_size_error]: blueprint
    eq:lt:gaussian-curved, estimate used in Lemma 2.2. *)
Lemma aer_horizontal_size_error : ON (Y0 Z) <= OT D + a.
Proof.
apply: (le_trans (hom_operator_norm_sub_bound hB hB basis (lift D) (Y0 Z))).
exact (lerD (aer_horizontal_transport_norm frame D) bound).
Qed.

(** Source for [aer_horizontal_tilt_error]: blueprint eq:lt:gaussian-curved.
    Positivity of the tilt operator gives a factor of the tilt. *)
Lemma aer_horizontal_tilt_error (S : G) :
  `|IP (aer_tilt_operator Q S) (Y0 Z) - IP (aer_tilt_operator Q S) (lift D)| <=
    a * aer_tilt Q S.
Proof.
rewrite -(bilBr (inner_bilinear (hom_inner_productP hB hB basis)))
  (aer_pairing_trace _ (aer_tilt_symmetric Q S))
  (trace_cyclic _ _ (aer_tilt_operator Q S)).
apply: (le_trans (aer_tilt_trace_test Q S _)).
exact (ler_wpM2r (andP (aer_tilt_trace_square Q S).1).1 bound).
Qed.
End HorizontalContraction.
