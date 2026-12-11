(** Federer (1969), 4.1.34, p. 394: moving a
    differentiated vector to the first slot gives the
    exact sign determined by its original position.
    Reuse the earlier exterior signed-interchange theorem.
     *)
From mathcomp Require Import all_boot all_order all_algebra.
From Federer Require Import Hom TensorUP Bilinear Exterior ExteriorAnticommutativity
  AlternatingForms AlternatingWords AlternatingExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [lie_form_word_move_to_front]: the sign
    when an argument crosses its ordered prefix, by
    1.3.1, p. 13, used in the double omission of
    Federer 4.1.34, p. 394. It holds also when the
    word has a degree different from that of the form. *)
Lemma lie_form_word_move_to_front (K:fieldType) (V:lmodType K) p
    (psi:A_m V K^o p) (s t:seq V) (v:V):
  form_words psi (s++v::t)=(-1:K)^+(size s)*form_words psi (v::s++t).
Proof.
have hSwap:=@exterior_words_anticommutative K V s [::v].
rewrite /= muln1 exterior_word_cons exterior_word_nil wedge_unitr in hSwap.
have hWord:exterior_word (s++v::t)=(-1:K)^+(size s)*:exterior_word (v::s++t).
  rewrite -exterior_word_cat !exterior_word_cons wedge_assoc hSwap
    (bilZl (wedge_bilinear V)) -wedge_assoc exterior_word_cat.
  by [].
have h:=congr1 (form_extension psi) hWord.
rewrite linearZ !form_extensionE /= in h.
exact:h.
Qed.

(** Source for [lie_predecessor_sign]: deleting an earlier
    slot lowers the later slot's position by one,
    accounting for the minus sign in the bracket sum,
    Federer 4.1.34, p. 394. *)
Lemma lie_predecessor_sign (K:fieldType) k:
  (0<k)%N->(-1:K)^+(k-1)= -((-1:K)^+k).
Proof.
case:k=>[|k] // _.
by rewrite subSS subn0 exprS mulN1r opprK.
Qed.
