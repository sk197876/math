(** OpenAI (2026), Lemma 2.2, blueprint lt:new-tilt.
    The horizontal block of the normal projection, its trace and
    its relation to the mixed block of the tangent projection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TiltBlock.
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

(** Source for [aer_perpendicularE]: blueprint eq:st:Be.
    Evaluation of the orthogonal projection onto the complement. *)
Lemma aer_perpendicularE (T : G) (v : V) : perp T v = v - P T v.
Proof. by rewrite (linB (hom_eval_linear v)) hom_of_linearE. Qed.

(** Source for [aer_perpendicular_symmetric]: blueprint lt:new-tilt,
    item:lt:tilt:B. *)
Lemma aer_perpendicular_symmetric (T : G) (v w : V) :
  B (perp T v) w = B v (perp T w).
Proof.
by rewrite !aer_perpendicularE (bilBl hb) (bilBr hb)
  (orthogonal_projector_symmetric (projection_grassmannP T)).
Qed.

(** Source for [aer_perpendicular_idempotent]: blueprint lt:new-tilt,
    item:lt:tilt:B. *)
Lemma aer_perpendicular_idempotent (T : G) (v : V) :
  perp T (perp T v) = perp T v.
Proof.
by rewrite !aer_perpendicularE (linB (hom_linear (P T)))
  (orthogonal_projector_idempotent (projection_grassmannP T)) subrr subr0.
Qed.

(** Source for [aer_tilt_operator]: blueprint eq:st:Be.
    The endomorphism B in the notation of the blueprint. *)
Definition aer_tilt_operator (S T : G) := hom_comp (P S) (hom_comp (perp T) (P S)).

(** Source for [aer_tilt]: blueprint eq:st:Be.
    The scalar e in the notation of the blueprint. *)
Definition aer_tilt (S T : G) := IP (P S) (perp T).

(** Source for [aer_mixed_operator]: blueprint lt:new-tilt.
    The mixed block M takes horizontal vectors into the normal space. *)
Definition aer_mixed_operator (S T : G) := hom_comp (perp S) (hom_comp (P T) (P S)).

Variables S T : G.
Local Notation F := (aer_tilt_operator S T).
Local Notation e := (aer_tilt S T).
Local Notation M := (aer_mixed_operator S T).
Local Notation hs := (projection_grassmannP S).
Local Notation ht := (projection_grassmannP T).

(** Source for [aer_tilt_symmetric]: blueprint lt:new-tilt,
    item:lt:tilt:B. The normal projection occurs between two
    horizontal projections. *)
Lemma aer_tilt_symmetric (x y : V) : B (F x) y = B x (F y).
Proof.
by rewrite /aer_tilt_operator !hom_compE (orthogonal_projector_symmetric hs)
  aer_perpendicular_symmetric (orthogonal_projector_symmetric hs).
Qed.

(** Source for [aer_tilt_supported]: blueprint lt:new-tilt,
    item:lt:tilt:B. *)
Lemma aer_tilt_supported :
  F = hom_comp (P S) F /\ F = hom_comp F (P S).
Proof.
by split; apply: hom_ext=> x; rewrite /aer_tilt_operator !hom_compE
  (orthogonal_projector_idempotent hs).
Qed.

(** Source for [aer_horizontal_block]: blueprint lt:new-tilt,
    item:lt:tilt:B. *)
Lemma aer_horizontal_block : hom_comp (P S) (hom_comp (P T) (P S)) = P S - F.
Proof.
apply: hom_ext=> x.
rewrite (linB (hom_eval_linear x)) /aer_tilt_operator !hom_compE
  aer_perpendicularE (linB (hom_linear (P S))) (orthogonal_projector_idempotent hs).
by rewrite subKr.
Qed.

(** Source for [aer_tilt_pairing]: blueprint lt:new-tilt,
    item:lt:tilt:B. The pairing agrees with the tilt form on the two
    horizontal components. *)
Lemma aer_tilt_pairing (x y : V) :
  B (F x) y = aer_tilt_form T (P S x) (P S y).
Proof.
by rewrite /aer_tilt_operator !hom_compE (orthogonal_projector_symmetric hs)
  aer_perpendicularE (bilBl hb) aer_tilt_formE.
Qed.

(** Source for [aer_tilt_positive]: blueprint lt:new-tilt,
    item:lt:tilt:B. *)
Lemma aer_tilt_positive (x : V) :
  B (F x) x = N (perp T (P S x))^+2 /\ 0 <= B (F x) x <= N (P S x)^+2.
Proof.
rewrite aer_tilt_pairing; split; first by rewrite inner_norm_sqr aer_perpendicularE.
exact: (aer_radial_defect_bounds T (P S x)).
Qed.

(** Source for [aer_tilt_complement]: blueprint lt:new-tilt,
    item:lt:tilt:e. Both projections have rank m. *)
Lemma aer_tilt_complement : e = m%:R - IP (P S) (P T).
Proof.
by rewrite /aer_tilt (bilBr (inner_bilinear hIP)) (inner_symmetric hIP (P S) Id)
  (allard_2_3_3 hs).1.
Qed.

(** Source for [aer_tilt_swap]: blueprint lt:new-tilt,
    item:lt:tilt:e. *)
Lemma aer_tilt_swap : e = IP (perp S) (P T).
Proof.
by rewrite aer_tilt_complement (bilBl (inner_bilinear hIP)) (allard_2_3_3 ht).1.
Qed.

(** Source for [aer_tilt_trace]: blueprint lt:new-tilt,
    item:lt:tilt:e. Cyclicity removes one of the horizontal projections. *)
Lemma aer_tilt_trace : e = tr F.
Proof.
rewrite /aer_tilt (inner_symmetric hIP) (allard_2_3_5 hs (perp T)).2.
rewrite /aer_tilt_operator (trace_cyclic _ _ (P S) (hom_comp (perp T) (P S))).
congr (tr _); by apply: hom_ext=> x; rewrite !hom_compE (orthogonal_projector_idempotent hs).
Qed.

(** Source for [aer_tilt_distance]: blueprint lt:new-tilt,
    item:lt:tilt:e. The distance is the one of Allard (1972), 2.3. *)
Lemma aer_tilt_distance :
  e = (hom_norm hB hB basis (P S - P T))^+2/2.
Proof.
have ss := (allard_2_3_3 hs).2; have tt := (allard_2_3_3 ht).2.
rewrite inner_norm_sqr in ss.
rewrite inner_norm_sqr in tt.
rewrite aer_tilt_complement inner_norm_sqr (bilBl (inner_bilinear hIP))
  !(bilBr (inner_bilinear hIP)) ss tt (inner_symmetric hIP (P T) (P S)).
lra.
Qed.
(** Source for [aer_gram_trace]: blueprint lt:new-tilt,
    item:lt:tilt:mixed. Evaluate the trace of the quadratic form
    and the square of the norm in the same orthonormal basis. *)
Lemma aer_gram_trace (L D : H) :
  (forall x, B (D x) x = B (L x) (L x)) -> tr D = (hom_norm hB hB basis L)^+2.
Proof.
move=> formula.
have orth := @coordinate_basis_orthonormal R n.
rewrite (trace_orthonormal hB basis basis orth) inner_norm_sqr
  (hom_inner_orthonormal_sum hB hB basis basis orth).
by apply: eq_bigr=> i _; rewrite formula.
Qed.

(** Source for [aer_cross_norm]: blueprint lt:new-tilt,
    item:lt:tilt:e. *)
Lemma aer_cross_norm : e = (hom_norm hB hB basis (hom_comp (perp T) (P S)))^+2.
Proof.
rewrite aer_tilt_trace; apply: aer_gram_trace=> x.
by rewrite (aer_tilt_positive x).1 inner_norm_sqr hom_compE.
Qed.

(** Source for [aer_radial_defect_tilt]: blueprint in:new-variables,
    eq:in:weightcomparison. This estimate yields 1−h ≤ e on
    horizontal vectors, with the convention at the zero vector. *)
Lemma aer_radial_defect_tilt (v : V) :
  P S v = v -> aer_radial_defect T v <= e * (N v)^+2 /\
    1-aer_radial_factor T v <= e.
Proof.
move=> horizontal.
pose L := hom_comp (perp T) (P S).
have bound := @hom_norm_vector_bound R V V B B hB hB n _ basis L v.
have lower := inner_norm_nonnegative hB (L v).
have sq := lerXn2r 2 lower (le_trans lower bound) bound.
rewrite exprMn -aer_cross_norm inner_norm_sqr /L hom_compE horizontal aer_perpendicularE in sq.
have tilt : 0 <= e by rewrite aer_tilt_distance divr_ge0 ?sqr_ge0 ?ler0n.
split; first exact: sq.
rewrite /aer_radial_factor subKr.
case: (eqVneq v 0)=> [->|nz].
- by rewrite inner_norm0 expr0n /= invr0 mulr0.
by rewrite ler_pdivrMr ?exprn_gt0 ?inner_norm_gt0.
Qed.

(** Source for [aer_mixed_pairing]: blueprint lt:new-tilt,
    item:lt:tilt:mixed. Subtract the horizontal contribution from
    the pairing of the full projections. *)
Lemma aer_mixed_pairing (x y : V) :
  B (M x) (M y) = B (F x) y - B (F x) (F y).
Proof.
have hx z : P S (P T (P S z)) = P S z - F z.
  have eqn := congr1 (fun U : H => U z) aer_horizontal_block.
  by rewrite !hom_compE (linB (hom_eval_linear z)) in eqn.
have fixed z : P S (F z) = F z by rewrite /aer_tilt_operator !hom_compE
  (orthogonal_projector_idempotent hs).
have first : B (P T (P S x)) (P T (P S y)) = B (P S x-F x) y.
  by rewrite (allard_2_3_1 ht) -(orthogonal_projector_symmetric hs) hx.
rewrite /aer_mixed_operator !hom_compE !aer_perpendicularE.
rewrite -/(aer_tilt_form S (P T (P S x)) (P T (P S y))) aer_tilt_formE first.
have left : B (P S x) (F y) = B (F x) y.
  by rewrite (orthogonal_projector_symmetric hs) (fixed y) aer_tilt_symmetric.
have right : B (F x) (P S y) = B (F x) y.
  by rewrite -(orthogonal_projector_symmetric hs) (fixed x).
rewrite -(allard_2_3_1 hs) !hx (bilBl hb) (bilBl hb)
  !(bilBr hb) left right (allard_2_3_1 hs).
ring.
Qed.

(** Source for [aer_mixed_adjoint]: blueprint lt:new-tilt,
    item:lt:tilt:mixed. *)
Lemma aer_mixed_adjoint :
  hom_comp (hom_of_linear (inner_adjoint hB hB basis (hom_as_linear M))) M =
    F - hom_comp F F.
Proof.
apply: hom_ext=> x.
apply/eqP; rewrite -subr_eq0; apply/eqP; apply: (inner_right_separates hB)=> y.
rewrite (bilBr hb) hom_compE hom_of_linearE
  (linB (hom_eval_linear x)) (bilBr hb) hom_compE.
rewrite (inner_adjointP hB hB basis (hom_as_linear M) y (M x)).
by rewrite aer_mixed_pairing !(aer_tilt_symmetric y) subrr.
Qed.

(** Source for [aer_mixed_bound]: blueprint lt:new-tilt,
    item:lt:tilt:mixed. *)
Lemma aer_mixed_bound (x : V) : N (M x)^+2 <= B (F x) x.
Proof.
by rewrite inner_norm_sqr aer_mixed_pairing; have := inner_nonnegative hB (F x); lra.
Qed.
End TiltBlock.
