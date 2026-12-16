(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The tilt paired with the error in the horizontal derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum.

From Federer Require Import RealNormUP InnerNormInequalities HomOperatorNorm.

From OpenAI2026aer Require Import LiftBlocks LiftMixed ShapeInverse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TiltDeviation.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp T := (Id - P T).
Variables S T : G.
Local Notation F := (aer_tilt_operator S T).
Local Notation M := (aer_mixed_operator S T).
Local Notation hs := (projection_grassmannP S).
Local Notation ht := (projection_grassmannP T).
Local Notation ON := (@euclidean_operator_norm R n n).

(** Source for [aer_tilt_tangent_pair]: blueprint lt:new-tilt,
    item:lt:tilt:e. *)
Lemma aer_tilt_tangent_pair : IP F (P S) = aer_tilt S T.
Proof.
by rewrite (aer_pairing_trace _ (aer_tilt_symmetric S T))
  -(aer_tilt_supported S T).2 -aer_tilt_trace.
Qed.

(** Source for [aer_tilt_deviation]: blueprint in:frequency,
    after eq:in:horizontalidentity. *)
Theorem aer_tilt_deviation (Y : H) (C : R) :
  ON (Y-P S) <= C -> `|IP F Y - aer_tilt S T| <= C*aer_tilt S T.
Proof.
move=> bound.
rewrite -[in X in `|_ - X|]aer_tilt_tangent_pair -(bilBr (inner_bilinear hIP))
  (aer_pairing_trace _ (aer_tilt_symmetric S T)) (trace_cyclic _ _ F).
apply: (le_trans (aer_tilt_trace_test S T (Y-P S))).
exact: (ler_wpM2r (andP (aer_tilt_trace_square S T).1).1 bound).
Qed.
End TiltDeviation.
