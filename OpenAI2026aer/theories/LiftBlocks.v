(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    The three contributions to the tangential divergence. *)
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

From Federer Require Import RealNormUP InnerNormInequalities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftBlocks.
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
Local Notation adj L := (hom_of_linear (inner_adjoint hB hB basis (hom_as_linear L))).
Local Notation orth := (@coordinate_basis_orthonormal R n).
Variables S T : G.
Local Notation F := (aer_tilt_operator S T).
Local Notation M := (aer_mixed_operator S T).
Local Notation hs := (projection_grassmannP S).
Local Notation ht := (projection_grassmannP T).

(** Source for [aer_pairing_trace]: blueprint lt:new-lift,
    eq:lt:lift:split, by Federer (1969), 1.7.9, p. 35. *)
Lemma aer_pairing_trace (D L Y : H) :
  (forall x y, B (D x) y = B x (L y)) ->
  IP D Y = tr (hom_comp L Y).
Proof.
move=> sym; rewrite (hom_inner_orthonormal_sum hB hB basis basis orth)
  (trace_orthonormal hB basis basis orth).
by apply: eq_bigr=> i _; rewrite hom_compE sym (inner_symmetric hB).
Qed.

(** Source for [aer_adjoint_pairing]: blueprint lt:new-lift,
    eq:lt:lift:split. *)
Lemma aer_adjoint_pairing (Y : H) (x y : V) : B (adj Y x) y = B x (Y y).
Proof.
rewrite hom_of_linearE (inner_symmetric hB) (inner_adjointP hB hB basis (hom_as_linear Y)).
exact: (inner_symmetric hB (Y y) x).
Qed.

(** Source for [aer_tangent_block]: blueprint lt:new-lift,
    eq:lt:lift:hh. Restrict both the domain and image to S. *)
Definition aer_tangent_block (Y : H) := hom_comp (P S) (hom_comp Y (P S)).
Local Notation D Y := (aer_tangent_block Y).

(** Source for [aer_tangent_block_trace]: blueprint lt:new-lift,
    eq:lt:lift:divergence. *)
Lemma aer_tangent_block_trace (Y : H) : tr (D Y) = IP Y (P S).
Proof.
rewrite (allard_2_3_5 hs Y).2 /aer_tangent_block (trace_cyclic _ _ (P S)).
congr (tr _); by apply: hom_ext=> x; rewrite !hom_compE (orthogonal_projector_idempotent hs).
Qed.

(** Source for [aer_tangent_block_test]: blueprint lt:new-lift,
    eq:lt:lift:split. The normal components of Y do not contribute
    to its pairing with the tilt block. *)
Lemma aer_tangent_block_test (Y : H) : tr (hom_comp (D Y) F) = IP F Y.
Proof.
rewrite (aer_pairing_trace Y (aer_tilt_symmetric S T)).
rewrite /aer_tangent_block.
have step : hom_comp (hom_comp (P S) (hom_comp Y (P S))) F =
    hom_comp (P S) (hom_comp Y F).
  apply: hom_ext=> x; rewrite !hom_compE.
  by rewrite -[P S (F x)](hom_compE (P S) F x) -(aer_tilt_supported S T).1.
rewrite step (trace_cyclic _ _ (P S)) (trace_cyclic _ _ F Y).
congr (tr _); apply: hom_ext=> x; rewrite !hom_compE.
by rewrite (orthogonal_projector_idempotent hs).
Qed.
Local Notation Mt := (hom_comp (P S) (hom_comp (P T) (perp S))).
Local Notation W := (hom_comp (perp S) (hom_comp (P T) (perp S))).

(** Source for [aer_projection_blocks]: blueprint lt:new-lift,
    eq:lt:lift:split. Decompose the projection into four blocks. *)
Lemma aer_projection_blocks : P T = P S - F + M + Mt + W.
Proof.
rewrite -(aer_horizontal_block S T) /aer_mixed_operator.
apply: hom_ext=> x.
rewrite 3!(linD (hom_eval_linear x)).
rewrite !hom_compE.
have join y : P S y + perp S y = y by rewrite aer_perpendicularE addrC subrK.
by rewrite join -addrA join -(linD (hom_linear (P T))) join.
Qed.

(** Source for [aer_normal_block_vanishes]: blueprint lt:new-lift,
    eq:lt:lift:normal and eq:lt:lift:split. If Y maps the normal
    space into the tangent space its pairing with W vanishes. *)
Lemma aer_normal_block_vanishes (Y : H) :
  (forall v, P S v = 0 -> P S (Y v) = Y v) -> IP W Y = 0.
Proof.
move=> normal.
have sym x y : B (W x) y = B x (W y).
  by rewrite !hom_compE aer_perpendicular_symmetric (orthogonal_projector_symmetric ht)
    aer_perpendicular_symmetric.
rewrite (aer_pairing_trace Y sym).
have step : hom_comp W Y = hom_comp (perp S) (hom_comp (P T) (hom_comp (perp S) Y)).
  by apply: hom_ext=> x; rewrite !hom_compE.
rewrite step (trace_cyclic _ _ (perp S)) (trace_orthonormal hB basis basis orth).
apply: big1=> i _; rewrite !hom_compE.
pose v := perp S (coordinate_basis R i).
have n0 : P S v = 0 by rewrite /v aer_perpendicularE (linB (hom_linear (P S)))
  (orthogonal_projector_idempotent hs) subrr.
have zero : perp S (Y v) = 0 by rewrite aer_perpendicularE (normal _ n0) subrr.
by rewrite zero (lin0 (hom_linear (P T))) (bil0l hb).
Qed.

(** Source for [aer_lift_split]: blueprint lt:new-lift,
    eq:lt:lift:split. In the mixed pairing M already vanishes on
    the normal space and has normal image. *)
Theorem aer_lift_split (Y : H) :
  (forall v, P S v = 0 -> P S (Y v) = Y v) ->
  IP Y (P T) = tr (D Y) - tr (hom_comp (D Y) F) + IP (Y + adj Y) M.
Proof.
move=> normal.
have sym x y : B (Mt x) y = B x (M y).
  by rewrite /aer_mixed_operator !hom_compE (orthogonal_projector_symmetric hs)
    (orthogonal_projector_symmetric ht) aer_perpendicular_symmetric.
have mixed : IP Mt Y = IP (adj Y) M.
  by rewrite (aer_pairing_trace Y sym) (aer_pairing_trace M (aer_adjoint_pairing Y))
    (trace_cyclic _ _ M Y).
rewrite aer_tangent_block_trace aer_tangent_block_test (inner_symmetric hIP Y (P T))
  aer_projection_blocks.
rewrite 3!(bilDl (inner_bilinear hIP)) (bilBl (inner_bilinear hIP)).
rewrite mixed (aer_normal_block_vanishes normal) addr0 (bilDl (inner_bilinear hIP)).
by rewrite (inner_symmetric hIP (P S)) (inner_symmetric hIP M) addrA.
Qed.
End LiftBlocks.
