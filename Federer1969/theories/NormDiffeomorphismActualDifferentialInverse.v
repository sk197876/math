(** Federer (1969), 4.1.31, p. 391:
    an original class-one diffeomorphism has
    inverse actual differentials at every
    domain point. Reuse the derivative
    chain rule of 3.1.1 and
    the existing sealed differential graph. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom TensorUP RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormDifferentialInverseIdentities InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentMapDifferential
  CurrentClassOneCompactPlateau.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ActualInverseDifferentials.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variables (U V : set X) (f g : X -> X).
Hypothesis hD : is_norm_diffeomorphism hNX hNX U V f g 1%N.
Local Notation Df := (@current_map_differential R n n U f).
Local Notation Dg := (@current_map_differential R n n V g).

(** Source for [norm_diffeomorphism_actual_differential_left_inverse]:
    the original inverse differential used
    to transport orientation in 4.1.31,
    p. 391. No selected derivative
    field or inverse-linear-map premise is added. *)
Theorem norm_diffeomorphism_actual_differential_left_inverse x :
  U x -> cancel (Df x) (Dg (f x)).
Proof.
move=> hx.
have hf := (@norm_class_firstP R X X NX NX hNX hNX U f).1
  (norm_diffeomorphism_forward_class hD).
have hg := (@norm_class_firstP R X X NX NX hNX hNX V g).1
  (norm_diffeomorphism_inverse_class hD).
have hDf := @current_class_one_map_differential_actual R n n U f hf x hx.
have hDg := @current_class_one_map_differential_actual R n n V g hg (f x)
  (@norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N hD x hx).
have hIdentity := @norm_differentials_left_inverse R X X NX NX hNX hNX
  U V f g x (Df x) (Dg (f x))
  (@norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N hD)
  (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX U V f g 1%N hD)
  hDf hDg.
move=> v; exact: (congr1 (fun L : Hom X X => L v) hIdentity).
Qed.

(** Source for [norm_diffeomorphism_actual_differential_right_inverse]:
    both original differentials are inverse,
    supporting the tangent-plane equality in
    4.1.31, p. 391. This is
    the same preceding chain rule
    applied to the original inverse map. *)
Theorem norm_diffeomorphism_actual_differential_right_inverse x :
  U x -> cancel (Dg (f x)) (Df x).
Proof.
move=> hx.
have hf := (@norm_class_firstP R X X NX NX hNX hNX U f).1
  (norm_diffeomorphism_forward_class hD).
have hg := (@norm_class_firstP R X X NX NX hNX hNX V g).1
  (norm_diffeomorphism_inverse_class hD).
have hy := @norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N hD x hx.
have hDf := @current_class_one_map_differential_actual R n n U f hf x hx.
have hDg := @current_class_one_map_differential_actual R n n V g hg (f x) hy.
have hAt : has_norm_differential NX NX U f (g (f x)) (Df x).
  by rewrite (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
    U V f g 1%N hD x hx).
have hIdentity := @norm_differentials_left_inverse R X X NX NX hNX hNX
  V U g f (f x) (Dg (f x)) (Df x)
  (@norm_diffeomorphism_inverse_maps R X X NX NX hNX hNX U V f g 1%N hD)
  (@norm_diffeomorphism_right_inverse R X X NX NX hNX hNX U V f g 1%N hD)
  hDg hAt.
move=> v; exact: (congr1 (fun L : Hom X X => L v) hIdentity).
Qed.
End ActualInverseDifferentials.
