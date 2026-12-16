(** OpenAI (2026), Lemma 8.1. The exponential used to change the normal frame. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormRegularity
  NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormOperatorNormUP NormRegularityDerivativeField NormClassOneLocalLipschitz
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanHomOperator EuclideanAdjoint
  InnerProductUP InnerProductLaws AdjointLaws AlgebraUP EuclideanEndomorphismAlgebra EuclideanEndomorphismExponential.
From OpenAI2026aer Require Import InwardGaugeLipschitz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeExponential.
Variables (R : realType) (j : nat).
Local Notation Z := (R_n R j).
Local Notation H := (Hom Z Z).
Local Notation hz := (@euclidean_inner_productP R j).
Local Notation B := (@euclidean_inner_product R j).
Local Notation N := (inner_norm hz).
Local Notation O := (@euclidean_operator_norm R j j).
Local Notation G := (@euclidean_operator_norm_is_norm R j j).
Local Notation adj := (@euclidean_adjoint R j).
Local Notation X := (@euclidean_endomorphism_algebra R j).
Local Notation Id := (hom_of_linear (linear_id Z)).


(** Source for [aer_inward_skew]: blueprint st:centre and
    Federer (1969), 5.4.11, p. 633. *)
Definition aer_inward_skew (A : H) :=
  forall v w, B (A v) w = - B v (A w).

(** Source for [aer_inward_rotation]: blueprint st:centre.
    The exponential preserves the scalar product and is onto. *)
Definition aer_inward_rotation (A : H) :=
  (forall v w, B (A v) (A w) = B v w) /\ forall w, exists v, A v = w.

(** Source for [aer_inward_skew_adjoint]: blueprint st:centre. *)
Lemma aer_inward_skew_adjoint A :
  aer_inward_skew A -> adj A = -A.
Proof.
move=> skew; apply: hom_ext=> v; apply: (inner_vectors_ext hz)=> w.
by rewrite euclidean_adjoint_pairing skew -[(-A)]scaleN1r (linZ (hom_eval_linear _))
  (bilZr (inner_bilinear hz)) scaleN1r.
Qed.

(** Source for [aer_inward_rotation_of_inverse]: blueprint st:centre.
    The adjoint of the exponential of a skew map is its inverse. *)
Lemma aer_inward_rotation_of_inverse A :
  hom_comp (adj A) A = Id -> hom_comp A (adj A) = Id -> aer_inward_rotation A.
Proof.
move=> left right; split.
- move=> v w; rewrite -euclidean_adjoint_pairing.
  by rewrite -hom_compE left hom_of_linearE.
move=> w; exists (adj A w).
by rewrite -hom_compE right hom_of_linearE.
Qed.

(** Source for [aer_inward_exponential]: blueprint eq:in:bulksigned
    and Federer (1969), 5.4.11, p. 633. The first differential
    of the exponential at zero is the identity. Record the
    two Lipschitz bounds needed for a uniform change of frame. *)
Definition aer_inward_exponential (E : H -> H) (D : H -> Hom H H) (L a : R) :=
  norm_class_all_orders G G setT E /\
  (forall x, has_norm_differential O O setT E x (D x)) /\
  (forall x, aer_inward_skew x -> aer_inward_rotation (E x)) /\
  1 <= L /\ 0 < a /\
  forall x, O x < a ->
    O (E x-Id) <= L*O x /\
    forall u, O (D x u) <= L*O u /\ O (D x u-u) <= L*O x*O u.

(** Source for [aer_inward_exponential_exists]: blueprint eq:in:bulksigned.
    Use the smooth exponential of endomorphisms, with the
    operator norm throughout. *)
Theorem aer_inward_exponential_exists :
  exists E D L a, aer_inward_exponential E D L a.
Proof.
have [E [_ [smooth [zero [first [_ [_ [_ [orth _]]]]]]]]] :=
  @euclidean_endomorphism_exponential_exists R j.
have [D field] := (@norm_class_firstP R H H O O G G setT E).1 (smooth 1%N).
have diff x (_ : @setT H x) := @norm_class_one_differential R H H O O setT E D field x I.
have [L [a [lp ap _ bound close]]] :=
  @aer_inward_gauge_lipschitz R H H O O G G setT E D I (smooth 2%N) diff.
have origin : D 0 = hom_of_linear (linear_id H) :=
  norm_differential_unique G G (diff 0 I) first.
exists E,D,L,a; split=> //; split; first by move=> x; exact (diff x I).
split.
- move=> x skew.
  have [left right] := orth x (aer_inward_skew_adjoint skew).
  exact (aer_inward_rotation_of_inverse left right).
split=> //; split=> // x nx.
have n0 : O 0 < a by rewrite (real_seminorm_zero G.1).
have [small near] := close x 0 nx n0.
change (E 0 = Id) in zero.
rewrite zero subr0 in small.
split=> // u; split; first exact (bound _ nx u).
by move: (near u); rewrite origin hom_of_linearE subr0.
Qed.
End InwardGaugeExponential.
