(** OpenAI (2026), Lemma 8.1.
    The tilt paired with the radial term of the derivative. *)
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

From Federer Require Import OrthonormalBilinearCoordinates OrthonormalParseval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ThinRank.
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

Local Notation orth := (@coordinate_basis_orthonormal R n).
Local Notation e := (aer_tilt S T).

(** Source for [aer_tilt_rank_one]: blueprint in:collar,
    eq:in:radialfield. Compute the pairing with the rank one
    operator in an orthonormal basis of the ambient space. *)
Lemma aer_tilt_rank_one (u : V) (a : R) (D : H) :
  P S u = u -> (forall v, D v = (a*B u v) *: u) ->
  IP F D = a*aer_radial_defect T u.
Proof.
move=> tang rank.
have pair : B u (F u) = aer_radial_defect T u.
  by rewrite (inner_symmetric hB u (F u)) (aer_tilt_pairing S T) tang.
rewrite -pair (hom_inner_orthonormal_sum hB hB basis basis orth)
  (@orthonormal_basis_bilinear_coordinates R V B hb _ _ orth basis u (F u))
  mulr_sumr.
apply: eq_bigr=> i _.
by rewrite rank (inner_scaler hB) aer_tilt_symmetric
  (inner_symmetric hB _ (F u)) !(orthonormal_basis_inner_coordinate hB orth basis) mulrA.
Qed.

(** Source for [aer_thin_tilt_test]: blueprint in:collar,
    after eq:in:radialfield. The operator norm of the
    remainder is multiplied by the tilt. *)
Theorem aer_thin_tilt_test (u : V) (a C D0 : R) (D Y : H) :
  P S u = u -> (forall v, D v = (a*B u v) *: u) ->
  `|a| <= D0 -> ON (Y-D) <= C ->
  `|IP F Y| <= D0*aer_radial_defect T u + C*e.
Proof.
move=> tang rank small bound.
have error : `|IP F Y-IP F D| <= C*e.
  rewrite -(bilBr (inner_bilinear hIP)) (aer_pairing_trace _ (aer_tilt_symmetric S T))
    (trace_cyclic _ _ F).
  apply: (le_trans (aer_tilt_trace_test S T (Y-D))).
  exact: (ler_wpM2r (andP (aer_tilt_trace_square S T).1).1 bound).
rewrite -[IP F Y](subrK (IP F D)) addrC.
apply: (le_trans (ler_normD _ _)).
apply: lerD=> //.
have bp := (andP (aer_radial_defect_bounds T u)).1.
rewrite (aer_tilt_rank_one tang rank) normrM (ger0_norm bp).
exact (ler_wpM2r bp small).
Qed.

End ThinRank.
