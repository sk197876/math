(** Federer (1969), 5.4.11, p. 633. The linear skew correction
    cancels the diagonal blocks of the derivative of an orthogonal frame. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom AlgebraUP Bilinear.
From Federer Require Import EuclideanEndomorphismAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FrameBlockCorrection.
Variables (R : realType) (n : nat).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation mul := (alg_mul A).
Local Notation one := (alg_one A).
Local Notation hb := (alg_bilinear A).
Local Notation adj := (@euclidean_endomorphism_adjoint R n).

(** Source for [endomorphism_sandwich]:
    5.4.11, p. 633. The two diagonal block formulas for the correction.
    This definition expresses a block as precomposition and
    postcomposition with the projections. *)
Definition endomorphism_sandwich (a b k : A) := mul a (mul k b).
Local Notation K := endomorphism_sandwich.

(** Source for [endomorphism_sandwich_linear]:
    5.4.11, p. 633. The requirement that the block correction be linear in
    the direction. This supporting lemma gives linearity of compression. *)
Lemma endomorphism_sandwich_linear a b : linear (K a b).
Proof. by move=> c x y; rewrite /K (bilDl hb) (bilZl hb) (bilDr hb) (bilZr hb). Qed.

(** Source for [endomorphism_sandwich_neg]:
    5.4.11, p. 633. The negative diagonal blocks of the correction. This
    supporting lemma commutes compression with negation. *)
Lemma endomorphism_sandwich_neg a b k : K a b (-k) = -K a b k.
Proof. by rewrite -[(-k)]scaleN1r (linZ (endomorphism_sandwich_linear a b)) scaleN1r. Qed.

(** Source for [endomorphism_sandwich_comp]:
    5.4.11, p. 633. The diagonal block and off-diagonal formulas for the
    correction. This supporting lemma describes repeated compression by
    composition. *)
Lemma endomorphism_sandwich_comp a b c d k : K a b (K c d k)=K (mul a c) (mul d b) k.
Proof. by rewrite /K !alg_assoc. Qed.

(** Source for [endomorphism_sandwich_adjoint]:
    5.4.11, p. 633. The skew-adjoint condition on the correction. This
    supporting lemma gives the adjoint of a compression. *)
Lemma endomorphism_sandwich_adjoint a b k : adj (K a b k)=K (adj b) (adj a) (adj k).
Proof. by rewrite /K !euclidean_endomorphism_adjoint_product alg_assoc. Qed.

Variable p : A.
Local Notation q := (one-p).
(** Source for [osculating_frame_block_correction]:
    5.4.11, p. 633. The choice of the linear correction after the
    derivative formula. This definition takes the negative of the two
    diagonal compressions. *)
Definition osculating_frame_block_correction (k : A) := -(K p p k + K q q k).
Local Notation B := osculating_frame_block_correction.

(** Source for [osculating_frame_block_correction_linear]:
    5.4.11, p. 633. The linearity requirement on the correction. This
    supporting lemma gives the linearity of the sum of compressions. *)
Lemma osculating_frame_block_correction_linear : linear B.
Proof.
move=> c x y; rewrite /B !(endomorphism_sandwich_linear _ _).
by rewrite addrACA -scalerDr opprD scalerN.
Qed.

(** Source for [osculating_frame_block_correction_laws]:
    5.4.11, p. 633. The choice of the linear correction in the last
    paragraph. Direct formalisation of skew-adjointness, preservation of
    the first subspace, and cancellation of the two diagonal compressions
    for a self-adjoint idempotent and its complement. *)
Theorem osculating_frame_block_correction_laws (k : A) :
  adj p=p -> mul p p=p -> adj k=-k ->
  adj (B k)= -B k /\ mul p (B k)=mul (B k) p /\
  K p p (k+B k)=0 /\ K q q (k+B k)=0.
Proof.
move=> hp hp2 hk.
have hq : adj q=q.
  change (hom_as_linear adj (one-p)=one-p).
  rewrite linearB.
  change (adj one - adj p=one-p).
  by rewrite euclidean_endomorphism_adjoint_identity hp.
have hpq : mul p q=0 by rewrite (bilBr hb) alg_unitr hp2 subrr.
have hqp : mul q p=0 by rewrite (bilBl hb) alg_unitl hp2 subrr.
have hq2 : mul q q=q by rewrite [mul q q](bilBr hb) alg_unitr hqp subr0.
have hK0l a b : K 0 a b=0 by rewrite /K (bil0l hb).
have hKL a b : K a b (B k) = -(K a b (K p p k)+K a b (K q q k)).
  by rewrite /B endomorphism_sandwich_neg (linD (endomorphism_sandwich_linear a b)).
split.
- change (hom_as_linear adj (B k)= -B k).
  rewrite /B linearN linearD.
  change (-(adj (K p p k) + adj (K q q k)) = -B k).
  rewrite !endomorphism_sandwich_adjoint hp hq hk.
  rewrite !endomorphism_sandwich_neg.
  by rewrite -opprD.
split.
- have hR x y : mul x (-y) = -mul x y.
    by rewrite -[(-y)]scaleN1r (bilZr hb) scaleN1r.
  have hL x y : mul (-x) y = -mul x y.
    by rewrite -[(-x)]scaleN1r (bilZl hb) scaleN1r.
  rewrite /B hR hL (bilDr hb) (bilDl hb) /K.
  have el1 : mul p (mul p (mul k p))=mul p (mul k p) by rewrite alg_assoc hp2.
  have el2 : mul p (mul q (mul k q))=0 by rewrite alg_assoc hpq (bil0l hb).
  have er1 : mul (mul p (mul k p)) p=mul p (mul k p) by rewrite -!alg_assoc hp2.
  have er2 : mul (mul q (mul k q)) p=0 by rewrite -!alg_assoc hqp !(bil0r hb).
  by rewrite el1 el2 er1 er2.
split.
- rewrite (linD (endomorphism_sandwich_linear p p)) hKL !endomorphism_sandwich_comp hp2 hpq hqp hK0l addr0 subrr.
  by [].
rewrite (linD (endomorphism_sandwich_linear q q)) hKL !endomorphism_sandwich_comp hq2 hpq hqp hK0l add0r subrr.
by [].
Qed.
End FrameBlockCorrection.
