(** Federer (1969), 4.1.31, pp. 389, 391:
    expose the global orientation sign only
    after its independent existence theorem.
    The opaque scalar retains its two-sign
    and actual differential laws; no chosen
    reference point is part of the interface. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  TopDegreeDiffeomorphismSignUP TopDegreeDiffeomorphismSignExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Module Type TopDegreeDiffeomorphismSignSignature.
(** Source for [value]: the single global
    sign of the image orientation on
    R^n, 4.1.31, p. 391. *)
Parameter value : forall (R : realType) (h2 : (1+1:R)!=0) n
    (hPositive : (0<n)%N) (f g : R_n R n->R_n R n),
  is_norm_diffeomorphism
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (fun _=>True) (fun _=>True) f g 1%N -> R.
(** Source for [laws]: the two signs
    and every normalized actual differential
    value of 4.1.31, pp. 389, 391. *)
Parameter laws : forall (R : realType) (h2 : (1+1:R)!=0) n
    (hPositive : (0<n)%N) (f g : R_n R n->R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True) (fun _=>True) f g 1%N),
  @is_top_degree_diffeomorphism_sign R h2 n f
    (@value R h2 n hPositive f g hD).
End TopDegreeDiffeomorphismSignSignature.

Module TopDegreeDiffeomorphismSign : TopDegreeDiffeomorphismSignSignature.
(** Source for [value]: seal the preceding
    proved sign existence for 4.1.31,
    p. 391. *)
Definition value (R : realType) (h2 : (1+1:R)!=0) n
    (hPositive : (0<n)%N) (f g : R_n R n->R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True) (fun _=>True) f g 1%N) : R :=
  projT1 (cid (@top_degree_diffeomorphism_sign_exists R h2 n hPositive f g hD)).
(** Source for [laws]: the opaque selected
    value retains the original independent
    laws used on p. 391.
    See Federer 4.1.31, pp. 389, 391. *)
Lemma laws (R : realType) (h2 : (1+1:R)!=0) n
    (hPositive : (0<n)%N) (f g : R_n R n->R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True) (fun _=>True) f g 1%N) :
  @is_top_degree_diffeomorphism_sign R h2 n f
    (@value R h2 n hPositive f g hD).
Proof.
exact: (projT2 (cid (@top_degree_diffeomorphism_sign_exists R h2 n hPositive f g hD))).
Qed.
End TopDegreeDiffeomorphismSign.
