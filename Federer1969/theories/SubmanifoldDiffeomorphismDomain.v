(** Federer (1969), 4.1.31, p. 391:
    the original class-one diffeomorphism
    identifies B with its actual image.
    These domain laws retain its given
    inverse and require no selected points. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormClassZeroTopology NormRegularity NormDiffeomorphismUP
  MetricSubsetCorestriction IsotropyGroupTopology SubtypeCompactHausdorff
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section DiffeomorphismSubmanifoldDomain.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables (U V B : set X) (f g : X -> X).
Hypothesis hD : is_norm_diffeomorphism hNX hNX U V f g 1%N.
Hypothesis hBU : B `<=` U.
Local Notation C := (f @` B).

(** Source for [submanifold_diffeomorphism_image_in_domain]:
    the actual image f(B) lies
    in the given open target,
    as in 4.1.31, p. 391. *)
Lemma submanifold_diffeomorphism_image_in_domain : C `<=` V.
Proof.
move=> y [x hx <-].
exact: (@norm_diffeomorphism_maps R X X NX NX hNX hNX U V f g 1%N
  hD x (@hBU x hx)).
Qed.

(** Source for [submanifold_diffeomorphism_inverse_in_manifold]:
    the original inverse of a point
    of f(B) belongs to B,
    supporting 4.1.31, p. 391. *)
Lemma submanifold_diffeomorphism_inverse_in_manifold y :
  C y -> B (g y).
Proof.
move=> [x hx <-].
by rewrite (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
  U V f g 1%N hD x (@hBU x hx)).
Qed.

(** Source for [submanifold_diffeomorphism_inverse_on_image]:
    identify the actual point types
    of B and f(B), rather
    than choosing fibre representatives in
    4.1.31, p. 391. *)
Definition submanifold_diffeomorphism_inverse_on_image
    (y : set_type (C : set XT)) : set_type (B : set XT) :=
  exist _ (g (set_val y))
    (mem_set (submanifold_diffeomorphism_inverse_in_manifold (set_valP y))).

(** Source for [submanifold_diffeomorphism_inverse_on_image_continuous]:
    the original continuous inverse
    restricts continuously to f(B),
    supporting the orienting-field topology
    of 4.1.31, p. 391. *)
Theorem submanifold_diffeomorphism_inverse_on_image_continuous :
  continuous submanifold_diffeomorphism_inverse_on_image.
Proof.
apply: (@metric_subset_corestriction_continuous R XT
  [the topologicalType of set_type (C : set XT)] B
  (fun y => g (set_val y))).
move=> y.
have hG := @norm_class_zero_continuous_at R X X NX NX hNX hNX
  V g (set_val y)
  (norm_class_continuous (norm_diffeomorphism_inverse_class hD))
  (submanifold_diffeomorphism_image_in_domain (set_valP y)).
exact: (continuous_comp (@set_type_val_continuous XT C y) hG).
Qed.
End DiffeomorphismSubmanifoldDomain.

(** Source for [norm_diffeomorphism_inverse_compact]: the
    compact localization of the original
    inverse in 4.1.31, p. 391.
    Compact subsets of the actual
    open target have compact inverse
    images inside the original source. *)
Theorem norm_diffeomorphism_inverse_compact (R : realType) n
    (U V : set (R_n R n)) (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) :
  compact K -> K `<=` V ->
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) (g @` K) /\
  g @` K `<=` U.
Proof.
move=> hK hKV.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose VT := [the topologicalType of set_type (V : set XT)].
have hCompact : @compact VT (set_val @^-1` K).
  exact: (@set_type_compact_preimage XT V K hK hKV).
have hG : continuous (fun y : VT => (g (set_val y) : XT)).
  exact: (@norm_class_zero_restriction_continuous R X X NX NX hNX hNX
    V g (norm_class_continuous (norm_diffeomorphism_inverse_class hD))).
have hImage : @compact XT ((fun y : VT => g (set_val y)) @` (set_val @^-1` K)).
  apply: continuous_compact hCompact.
  exact: continuous_subspaceT hG.
have hSame : ((fun y : VT => g (set_val y)) @` (set_val @^-1` K))=g @` K.
  apply/seteqP; split=> x.
  - move=> [y hy <-]; by exists (set_val y).
  - move=> [y hy <-].
    exists (exist _ y (mem_set (@hKV y hy))); by [].
split; first by rewrite -hSame.
move=> x [y hy <-].
exact: (@norm_diffeomorphism_inverse_maps R X X NX NX hNX hNX
  U V f g 1%N hD y (@hKV y hy)).
Qed.
