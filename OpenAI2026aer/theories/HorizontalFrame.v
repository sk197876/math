(** OpenAI (2026), Lemmas 2.9 and 2.10. Transport of a base
    endomorphism by the orthonormal horizontal frame. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace.

From Federer Require Import HomSpaceTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalFrame.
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
Local Notation A := (@euclidean_inner_product R m).
Variables (Q : G) (E : J) (F : Hom V T).

(** Source for [aer_horizontal_frame]: blueprint st:scaling,
    eq:st:centre. The map F gives the horizontal coordinates. *)
Record aer_horizontal_frame : Prop := {
  aer_horizontal_isometry : forall v w, B (E v) (E w) = A v w;
  aer_horizontal_inverse : cancel E F;
  aer_horizontal_projection : forall w, E (F w) = P Q w
}.

Hypothesis frame : aer_horizontal_frame.

(** Source for [aer_horizontal_fixed]: blueprint lt:gaussian.
    The frame vectors are tangent. *)
Lemma aer_horizontal_fixed v : P Q (E v) = E v.
Proof. by rewrite -(aer_horizontal_projection frame) (aer_horizontal_inverse frame). Qed.

(** Source for [aer_horizontal_length]: blueprint lt:gaussian.
    The horizontal lift is isometric. *)
Lemma aer_horizontal_length v : N (E v) = NT v.
Proof.
by apply: inner_norm_value; [exact: inner_norm_nonnegative |
  rewrite inner_norm_sqr (aer_horizontal_isometry frame)].
Qed.

(** Source for [aer_horizontal_coordinates]: blueprint lt:gaussian.
    The coordinate map has norm at most one. *)
Lemma aer_horizontal_coordinates w : NT (F w) <= N w.
Proof.
have pr := projection_grassmannP Q.
rewrite -aer_horizontal_length (aer_horizontal_projection frame).
exact (allard_projector_nonexpansion (orthogonal_projector_idempotent pr)
  (orthogonal_projector_symmetric pr) w).1.
Qed.

(** Source for [aer_horizontal_adjoint]: blueprint lt:gaussian.
    The two maps in the frame are adjoints. *)
Lemma aer_horizontal_adjoint v w : A v (F w) = B (E v) w.
Proof.
by rewrite -(aer_horizontal_isometry frame) (aer_horizontal_projection frame)
  -(orthogonal_projector_symmetric (projection_grassmannP Q)) aer_horizontal_fixed.
Qed.

(** Source for [aer_horizontal_transport]: blueprint lt:gaussian,
    transport from the parameter space to the tangent plane. *)
Definition aer_horizontal_transport (D : Hom T T) :=
  hom_comp E (hom_comp D F).

(** Source for [aer_horizontal_transport_trace]: blueprint lt:gaussian.
    The coordinate and ambient traces agree. *)
Lemma aer_horizontal_transport_trace D : Tr (aer_horizontal_transport D) = tr D.
Proof.
rewrite /aer_horizontal_transport aer_rectangular_trace.
have eqn : hom_comp (hom_comp D F) E = D.
  by apply: hom_ext=> v; rewrite !hom_compE (aer_horizontal_inverse frame).
by rewrite eqn !trace_HomE.
Qed.
(** Source for [aer_horizontal_transport_norm]: blueprint
    eq:lt:gaussian-curved. The extension vanishes on the normal space. *)
Lemma aer_horizontal_transport_norm D : ON (aer_horizontal_transport D) <= OT D.
Proof.
have pos := hom_operator_norm_nonnegative hA hA (@coordinate_basisP R m) D.
apply: (@hom_operator_norm_least R V V B B hB hB n _ basis _ _ pos)=> w.
rewrite /aer_horizontal_transport !hom_compE aer_horizontal_length.
exact (le_trans (hom_operator_norm_bound hA hA (@coordinate_basisP R m) D (F w))
  (ler_wpM2l pos (aer_horizontal_coordinates w))).
Qed.

Variable S : G.
Local Notation L := (aer_tilt_operator Q S).
Local Notation C := (hom_comp F (hom_comp L E)).

(** Source for [aer_horizontal_tilt_trace]: blueprint lt:gaussian.
    The tilt vanishes on the normal space of the reference. *)
Lemma aer_horizontal_tilt_trace : tr C = aer_tilt Q S.
Proof.
rewrite -aer_horizontal_transport_trace aer_tilt_trace.
congr (Tr _).
have [left right] := aer_tilt_supported Q S.
have l u : P Q (L u) = L u by rewrite -(hom_compE (P Q) L) -left.
have r u : L (P Q u) = L u by rewrite -(hom_compE L (P Q)) -right.
by apply: hom_ext=> v; rewrite /aer_horizontal_transport !hom_compE
  !(aer_horizontal_projection frame) l r.
Qed.

(** Source for [aer_horizontal_gaussian_pairing]: blueprint
    eq:lt:gaussian-curved. The radial term is the squared normal
    projection of the vector E u on the varifold plane's complement. *)
Lemma aer_horizontal_gaussian_pairing (D : Hom T T) (u : T) (g : R) :
  (forall v, D v = g *: (v - A u v *: u)) ->
  IP L (aer_horizontal_transport D) =
    g * (aer_tilt Q S - aer_radial_defect S (E u)).
Proof.
move=> rule.
rewrite (aer_pairing_trace _ (aer_tilt_symmetric Q S)).
have image : hom_comp L (aer_horizontal_transport D) =
    aer_horizontal_transport (hom_comp C D).
  have left := (aer_tilt_supported Q S).1.
  have l v : P Q (L v) = L v by rewrite -(hom_compE (P Q) L) -left.
  by apply: hom_ext=> v; rewrite /aer_horizontal_transport !hom_compE
    (aer_horizontal_projection frame) l.
by rewrite image aer_horizontal_transport_trace (aer_gaussian_contraction C rule)
  aer_horizontal_tilt_trace !hom_compE aer_horizontal_adjoint (inner_symmetric hB)
  aer_tilt_pairing aer_horizontal_fixed.
Qed.
End HorizontalFrame.
