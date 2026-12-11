(** General topology supporting Federer (1969),
    4.1.31, p. 391: the actual
    global coordinate change preserves closure
    and the open-set boundary. Derive
    both statements from the previously
    specified inverse homeomorphism, without a
    new topological axiom. *)
From mathcomp Require Import all_boot boolp classical_sets topology.
From Federer Require Import HomeomorphismUP HomeomorphicImageClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [homeomorphism_closure_image]: the
    change of the original boundary
    coordinates in 4.1.31, p. 391,
    preserves closure. Apply the closure transport proved for
    3.2.36, pp. 272–273, to the two continuous inverse maps. *)
Theorem homeomorphism_closure_image (S T : topologicalType)
    (f : S->T) (g : T->S) :
  is_homeomorphism_with_inverse f g -> forall A : set S,
    f @` closure A=closure (f @` A).
Proof.
move=> [hf hg hgf hfg] A. symmetry.
exact: (@homeomorphic_image_closure S T f g A hgf hfg hf hg).
Qed.

(** Source for [homeomorphism_open_boundary_image]: the
    original boundary closure(A) minus A
    is carried to the same
    boundary of the coordinate image,
    supporting 4.1.31, p. 391.
    The set identity itself holds
    for every source subset. *)
Theorem homeomorphism_open_boundary_image (S T : topologicalType)
    (f : S->T) (g : T->S) :
  is_homeomorphism_with_inverse f g -> forall A : set S,
    f @` (closure A `\` A)=closure (f @` A) `\` (f @` A).
Proof.
move=> hH A.
rewrite -(@homeomorphism_closure_image S T f g hH A).
by rewrite (homeomorphism_with_inverse_image (closure A `\` A) hH)
  (homeomorphism_with_inverse_image (closure A) hH)
  (homeomorphism_with_inverse_image A hH).
Qed.
