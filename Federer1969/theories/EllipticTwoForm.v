(** Federer (1969), 5.2.3, pp. 534–536: symmetric bilinear
    integrands on Hom are precisely symmetric two-forms, as in
    the explicit example built from a two-by-two minor. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Bilinear InnerProductUP SymmetricForms
  WordEvaluation SymmetricFormWords EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section TwoForm.
Variable R : realType.
Variable V : lmodType R.
Variable S : V -> V -> R.
Hypothesis hS : is_symmetric_bilinear S.

(** Source for [elliptic_two_form_word]: the two argument slots
    of a symmetric form in Federer 1.10.1, pp. 43–44, applied to
    the explicit bilinear form on p. 536. *)
Local Definition elliptic_two_form_word (s : seq V) : R :=
  if s is [:: u; v] then S u v else 0.

(** Source for [elliptic_two_form_word_multilinear]: the two
    slot function is multilinear, as required by 1.10.1, p. 43,
    and applied to the example in Federer 5.2.3, p. 536. *)
Local Lemma elliptic_two_form_word_multilinear :
  @multilinear_words R V R^o elliptic_two_form_word.
Proof.
move=> [|u [|v [|w s]]] [|x [|y t]] a p q //=;
  try by rewrite scaler0 add0r.
- exact: (hS.1.1 x a p q).
- exact: (hS.1.2 u a p q).
Qed.

(** Source for [elliptic_two_form_word_symmetric]: exchanging
    the two argument slots preserves the value, Federer 1.10.1,
    p. 43, used on the form of 5.2.3, p. 536. *)
Local Lemma elliptic_two_form_word_symmetric s t :
  perm_eq s t -> elliptic_two_form_word s = elliptic_two_form_word t.
Proof.
move=> hP.
have hSize := perm_size hP.
case: s hP hSize=> [|u [|v [|w s]]] hP hSize;
  case: t hP hSize=> [|x [|y [|z t]]] hP hSize //=.
case: (eqVneq u x)=> [hux|hnux].
- subst x; have hT : perm_eq [:: v] [:: y] by move: hP; rewrite perm_cons.
  have hvy : v \in [:: y] by rewrite -(perm_mem hT) in_cons eqxx.
  by move: hvy; rewrite in_cons orbF=> /eqP ->.
- have huy : u = y.
    have hmem : u \in [:: x; y] by rewrite -(perm_mem hP) in_cons eqxx.
    move: hmem; rewrite !in_cons (negbTE hnux) orbF=> /eqP; exact.
  subst y.
  have hSwap : perm_eq [:: x; u] [:: u; x].
    change (is_true (perm_eq ([:: x] ++ [:: u]) ([:: u] ++ [:: x]))).
    by rewrite (perm_catC [:: x] [:: u]) perm_refl.
  have hP' := perm_trans hP hSwap.
  have hT : perm_eq [:: v] [:: x] by move: hP'; rewrite perm_cons.
  have hvx : v \in [:: x] by rewrite -(perm_mem hT) in_cons eqxx.
  move: hvx; rewrite in_cons orbF=> /eqP ->; exact: hS.2.
Qed.

(** Source for [elliptic_two_form_exists]: the symmetric
    bilinear form on p. 536 is an actual symmetric two-form in
    the sense of 1.10.1, with the two-slot evaluation in 5.2.3. *)
Theorem elliptic_two_form_exists :
  exists A : S_m V R^o 2, forall u v, elliptic_form_value A u v = S u v.
Proof.
exists (@sform_of_words R V R^o 2 elliptic_two_form_word
  elliptic_two_form_word_multilinear elliptic_two_form_word_symmetric).
by move=> u v; rewrite /elliptic_form_value sform_of_wordsE.
Qed.
End TwoForm.
