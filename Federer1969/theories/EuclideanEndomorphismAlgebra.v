(** Federer (1969), 5.4.11, p. 633. The algebra of Euclidean
    endomorphisms with its operator norm and adjoint. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom AlgebraUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductLaws AdjointLaws InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormOperatorNormUP CompleteMetricUP EuclideanOwnNormCompleteness
  ContinuousOperatorUP ContinuousOperatorAlgebraUP ContinuousOperatorAlgebraLaws
  EuclideanHomOperator EuclideanAdjoint EuclideanAdjointBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section EuclideanEndomorphisms.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hIP := (@euclidean_inner_productP R n).
Local Notation I := (hom_of_linear (linear_id X)).
Local Notation D := (@euclidean_adjoint R n).

(** Source for [euclidean_endomorphism_comp_bilinear]:
    5.4.11, p. 633. The powers of an endomorphism in the opening formula.
    This supporting lemma establishes bilinearity of composition. *)
Lemma euclidean_endomorphism_comp_bilinear : bilinear (@hom_comp R X X X).
Proof. exact (conj (@hom_precompose_linear R X X X) (@hom_postcompose_linear R X X X)). Qed.

(** Source for [euclidean_endomorphism_comp_associative]:
    5.4.11, p. 633. The powers of an endomorphism in the opening formula.
    This supporting lemma establishes associativity of composition. *)
Lemma euclidean_endomorphism_comp_associative : associative (@hom_comp R X X X).
Proof. by move=> f g h; apply: hom_ext=> x; rewrite !hom_compE. Qed.

(** Source for [euclidean_endomorphism_comp_left_id]:
    5.4.11, p. 633. The zeroth power in the opening formula. This
    supporting lemma identifies the left unit for composition. *)
Lemma euclidean_endomorphism_comp_left_id : left_id I (@hom_comp R X X X).
Proof. by move=> f; apply: hom_ext=> x; rewrite hom_compE hom_of_linearE. Qed.

(** Source for [euclidean_endomorphism_comp_right_id]:
    5.4.11, p. 633. The zeroth power in the opening formula. This
    supporting lemma identifies the right unit for composition. *)
Lemma euclidean_endomorphism_comp_right_id : right_id I (@hom_comp R X X X).
Proof. by move=> f; apply: hom_ext=> x; rewrite hom_compE hom_of_linearE. Qed.

(** Source for [euclidean_endomorphism_algebra]:
    5.4.11, p. 633. The powers of an endomorphism in the opening formula.
    This definition uses composition and the identity on the existing
    space of linear maps. *)
Definition euclidean_endomorphism_algebra : algebra R :=
  @Algebra R H (@hom_comp R X X X) I euclidean_endomorphism_comp_bilinear
    euclidean_endomorphism_comp_associative euclidean_endomorphism_comp_left_id
    euclidean_endomorphism_comp_right_id.

Local Notation A := euclidean_endomorphism_algebra.
Local Notation J := (hom_of_linear (linear_id H)).
Local Notation N := (@euclidean_operator_norm R n n).
Local Notation hN := (@euclidean_operator_norm_is_norm R n n).

(** Source for [euclidean_endomorphism_algebra_operator]:
    5.4.11, p. 633. The operator norm in the opening bounds. This
    supporting lemma puts the Euclidean endomorphism algebra into the
    continuous-operator algebra of 3.1.11. *)
Lemma euclidean_endomorphism_algebra_operator :
  @is_continuous_operator_algebra R X NX A J N.
Proof. by constructor; first exact: euclidean_hom_operator_space. Qed.

(** Source for [euclidean_endomorphism_norm_product]:
    5.4.11, p. 633. The operator-norm estimate in the opening paragraph.
    This supporting lemma bounds the norm of a composition by the product
    of the norms. *)
Lemma euclidean_endomorphism_norm_product (f g : A) :
  N (alg_mul A f g) <= N f * N g.
Proof.
exact (@operator_algebra_norm_product R X NX A J N euclidean_endomorphism_algebra_operator f g).
Qed.

(** Source for [euclidean_endomorphism_algebra_complete]:
    5.4.11, p. 633. The series defining the exponential. This supporting
    completeness result supplies the operator-norm limit. *)
Lemma euclidean_endomorphism_algebra_complete :
  is_complete_metric_space (real_norm_metric_space hN).
Proof.
exact (@operator_algebra_complete R X NX hNX A J N euclidean_endomorphism_algebra_operator
  (@euclidean_own_norm_complete R n)).
Qed.

(** Source for [euclidean_endomorphism_adjoint]:
    5.4.11, p. 633. The adjoint in the opening identity for exp. This
    definition gives the linear map on the endomorphism algebra. *)
Definition euclidean_endomorphism_adjoint : Hom A A :=
  @HomMap R A A D (introT (asboolP _) (@euclidean_adjoint_linear R n)).

(** Source for [euclidean_endomorphism_adjoint_identity]:
    5.4.11, p. 633. The adjoint in the opening identity for exp. This
    supporting lemma gives its value on the algebra unit. *)
Lemma euclidean_endomorphism_adjoint_identity : euclidean_endomorphism_adjoint (alg_one A) = alg_one A.
Proof.
apply: hom_ext=> y; apply: (inner_vectors_ext hIP)=> x.
change (ip x (D I y) = ip x (I y)).
by rewrite euclidean_adjoint_pairing !hom_of_linearE.
Qed.

(** Source for [euclidean_endomorphism_adjoint_product]:
    5.4.11, p. 633. The adjoint in the opening identity for exp. This
    supporting lemma gives the reversed order for a composition. *)
Lemma euclidean_endomorphism_adjoint_product (f g : A) :
  euclidean_endomorphism_adjoint (alg_mul A f g) =
  alg_mul A (euclidean_endomorphism_adjoint g) (euclidean_endomorphism_adjoint f).
Proof.
apply: hom_ext=> y; apply: (inner_vectors_ext hIP)=> x.
change (ip x (D (hom_comp f g) y) = ip x (hom_comp (D g) (D f) y)).
by rewrite euclidean_adjoint_pairing !hom_compE !euclidean_adjoint_pairing.
Qed.

(** Source for [euclidean_endomorphism_adjoint_bound]:
    5.4.11, p. 633. The adjoint in the opening identity for exp. This
    supporting estimate permits passage to the operator-norm limit. *)
Lemma euclidean_endomorphism_adjoint_bound (f : A) : N (euclidean_endomorphism_adjoint f) <= N f.
Proof.
pose hOp := @continuous_operator_norm_laws R X X NX NX H J N (@euclidean_hom_operator_space R n n).
apply: (norm_operator_least (hOp _)).
- exact (norm_operator_nonnegative (hOp f)).
- move=> x.
  change (NX (D f x) <= N f * NX x).
  apply: (@euclidean_adjoint_same_bound R n f (N f) (norm_operator_nonnegative (hOp f))).
  exact (norm_operator_bound (hOp f)).
Qed.
End EuclideanEndomorphisms.
