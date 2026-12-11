(** Federer (1969), 1.3.1, p. 13:
    exterior words span each homogeneous component.
    This public subspace form supports the exact
    Lambda_m ap Dg chain identity in 4.1.30,
    p. 388, including degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra.
From Federer Require Import ModuleQuotient ExteriorSealed GradedAlgebra GradedComponents
  ExteriorAlgebra ExteriorGrading FiniteExteriorPowers SimpleElementary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [exterior_power_subspace_contains_words]: the component
    spanning assertion of 1.3.1, p. 13,
    applied in 4.1.30, p. 388. The
    proof uses the earlier homogeneous-word induction. *)
Theorem exterior_power_subspace_contains_words (K:fieldType) (V:lmodType K) m
    (H:subspace (exterior_power V m)):
  (forall v:'I_m->V,H (e_lambda v (ord_tuple m)))->forall xi,H xi.
Proof.
move=>hWords xi.
pose C:=@component K (exterior_space V) (exterior_grading V) m.
have hAll:forall z,homogeneous (exterior_grading V) m z->H (C z).
  apply:(@exterior_component_induction K V m (fun z=>H (C z))).
  - by rewrite /C linear0;exact:subspace_zero.
  - move=>x y hx hy;rewrite /C linearD;exact:subspace_add hx hy.
  - move=>a x hx;rewrite /C linearZ;exact:subspace_scale _ hx.
  - move=>s hSize.
    pose t:m.-tuple V:=Tuple (introT eqP hSize).
    have hComponent:C (exterior_word s)=e_lambda idfun t.
      have hVal : component_val (e_lambda idfun t) = exterior_word s.
        by rewrite e_lambdaE map_id.
      by rewrite -hVal /C componentK.
    rewrite hComponent tuple_product;exact:hWords.
have h:=hAll (component_val xi) (component_homogeneous xi).
by rewrite /C componentK in h.
Qed.
