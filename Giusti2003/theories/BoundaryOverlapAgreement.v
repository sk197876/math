(** Giusti (2003), Theorem 10.3. An almost-everywhere
    equality on an intersection is available on either patch
    whenever the point lies in the other patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureRestriction MeasureAlmostUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Lemma giusti_10_3_overlap_almost_implication (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (A B P : set X) :
  measure_almost_everywhere (measure_restrict mu (A `&` B)) P ->
  measure_almost_everywhere (measure_restrict mu B) [set x | A x -> P x].
Proof.
rewrite /measure_almost_everywhere /measure_restrict.
have e : B `&` (~` [set x | A x -> P x]) = (A `&` B) `&` (~` P).
  apply/seteqP; split=> x.
  - move=> [hb hn]; split.
    + split=> //.
      case: (pselect (A x))=> // h0.
      by exfalso; apply: hn.
    by move=> hp; apply: hn.
  by move=> [[ha hb] hp]; split=> // h; apply: hp; exact: h ha.
by rewrite e.
Qed.
