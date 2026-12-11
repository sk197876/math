(** Federer (1969), 5.4.11, p. 633. The first and last
    coordinate projections for the two blocks of the frame. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Hom AlgebraUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdjoint InnerProductUP AdjointLaws EuclideanBlockLinearMaps EuclideanBlockProjection.
From Federer Require Import EuclideanEndomorphismAlgebra OsculatingFrameBlockCorrection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FrameCoordinateProjection.
Variables (R : realType) (m k : nat).
Local Notation V := (R_n R (m+k)).
Local Notation A := (@euclidean_endomorphism_algebra R (m+k)).
Local Notation B := (@euclidean_inner_product R (m+k)).
Local Notation hB := (@euclidean_inner_productP R (m+k)).
Local Notation first := (@euclidean_first_block_map R m k).
Local Notation last := (@euclidean_last_block_map R m k).
Local Notation firstRaw := (@euclidean_first_block R m k).
Local Notation lastRaw := (@euclidean_last_block R m k).
Local Notation addFirstRaw := (@euclidean_first_injection R m k).
Local Notation addLastRaw := (@euclidean_last_injection R m k).
Local Notation addFirst := (@euclidean_first_injection_map R m k).
Local Notation addLast := (@euclidean_last_injection_map R m k).
Local Notation adj := (@euclidean_endomorphism_adjoint R (m+k)).

(** Source for [osculating_frame_first_projection]:
    5.4.11, p. 633. The subspace spanned by the first coordinate vectors.
    This definition is projection onto that subspace by dropping the last
    coordinates and reinserting zeros. *)
Definition osculating_frame_first_projection : A := hom_comp addFirst first.
Local Notation p := osculating_frame_first_projection.

(** Source for [osculating_frame_first_projection_idempotent]:
    5.4.11, p. 633. The first coordinate subspace in the final paragraph.
    This supporting identity establishes idempotence of its projection. *)
Lemma osculating_frame_first_projection_idempotent : alg_mul A p p=p.
Proof.
apply: hom_ext=> x.
change (addFirstRaw (firstRaw (addFirstRaw (firstRaw x)))=addFirstRaw (firstRaw x)).
by rewrite euclidean_first_block_injectionK.
Qed.

(** Source for [osculating_frame_first_projection_self_adjoint]:
    5.4.11, p. 633. The split into two orthogonal coordinate subspaces.
    This supporting lemma establishes self-adjointness of the first
    projection. *)
Lemma osculating_frame_first_projection_self_adjoint : adj p=p.
Proof.
apply: hom_ext=> y; apply: (inner_vectors_ext hB)=> x.
change (B x (euclidean_adjoint p y)=B x (p y)).
rewrite euclidean_adjoint_pairing.
change (B (addFirstRaw (firstRaw x)) y = B x (addFirstRaw (firstRaw y))).
rewrite !euclidean_block_split_inner.
change (euclidean_inner_product (firstRaw (addFirstRaw (firstRaw x))) (firstRaw y) +
  euclidean_inner_product (lastRaw (addFirstRaw (firstRaw x))) (lastRaw y) =
  euclidean_inner_product (firstRaw x) (firstRaw (addFirstRaw (firstRaw y))) +
  euclidean_inner_product (lastRaw x) (lastRaw (addFirstRaw (firstRaw y)))).
rewrite !euclidean_first_block_injectionK !euclidean_last_block_first_injection.
by rewrite (bil0l (inner_bilinear (@euclidean_inner_productP R k)))
  (bil0r (inner_bilinear (@euclidean_inner_productP R k))) !addr0.
Qed.

(** Source for [osculating_frame_last_projection]:
    5.4.11, p. 633. The final block of coordinate vectors. This supporting
    identity identifies the complementary projection with truncation to
    the last block and reinsertion. *)
Lemma osculating_frame_last_projection : alg_one A-p=hom_comp addLast last.
Proof.
apply: hom_ext=>x.
change (x-addFirstRaw (firstRaw x)=addLastRaw (lastRaw x)).
by rewrite {1}(euclidean_block_linear_decomposition x) addrAC subrr add0r.
Qed.
(** Source for [osculating_frame_same_block_pairing]:
    5.4.11, p. 633. The last displayed pairing in the item. This
    supporting lemma gives equal-block orthogonality from the vanishing
    compressions. *)
Lemma osculating_frame_same_block_pairing (H : A) (v w : V) :
  @endomorphism_sandwich R (m+k) p p H=0 ->
  @endomorphism_sandwich R (m+k) (alg_one A-p) (alg_one A-p) H=0 ->
  (p v=v /\ p w=w) \/ (p v=0 /\ p w=0) -> B (H v) w=0.
Proof.
move=> hFirst hLast hBlock.
have hPair (P : A) : adj P = P -> P v=v -> P w=w ->
    @endomorphism_sandwich R (m+k) P P H=0 -> B (H v) w=0.
  move=> hP hV hW hPH.
  have he := congr1 (fun L : A => L v) hPH.
  change (P (H (P v))=0) in he.
  rewrite hV in he.
  have heq : B (H v) (adj P w)=B (P (H v)) w := euclidean_adjoint_pairing P (H v) w.
  by rewrite hP hW he (bil0l (inner_bilinear hB)) in heq.
case: hBlock=> [[hV hW]|[hV hW]].
- exact (hPair p osculating_frame_first_projection_self_adjoint hV hW hFirst).
pose q := alg_one A-p.
have hq : adj q=q.
  change (hom_as_linear adj (alg_one A-p)=q).
  rewrite linearB.
  change (adj (alg_one A) - adj p=q).
  by rewrite euclidean_endomorphism_adjoint_identity osculating_frame_first_projection_self_adjoint.
have eqQ z : q z=z-p z.
  pose ev := @hom_eval_linear R V V z.
  have h := linB ev (alg_one A:A) p.
  exact h.
have hqV : q v=v by rewrite eqQ hV subr0.
have hqW : q w=w by rewrite eqQ hW subr0.
exact (hPair q hq hqV hqW hLast).
Qed.
End FrameCoordinateProjection.
