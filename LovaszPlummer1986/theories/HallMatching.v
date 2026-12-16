(** Lovász and Plummer (1986), Matching Theory, Theorem 1.1.3, pp. 5–6.
    Halmos and Vaughan's induction on the size of the left vertex set. *)
From mathcomp Require Import all_boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Hall.
Variables L R : finType.
Variable adjacent : L -> R -> bool.

Definition hall_neighbors (A : {set L}) (B : {set R}) : {set R} :=
  [set y in B | [exists x in A, adjacent x y]].

Definition hall_matching (A : {set L}) (B : {set R})
    (f : L -> option R) : Prop :=
  (forall x, x \in A -> exists y, [ /\ y \in B, adjacent x y & f x = Some y]) /\
  {in A &, injective f}.

Lemma hall_neighbors_sub A B : hall_neighbors A B \subset B.
Proof. by apply/subsetP=> y; rewrite inE => /andP []. Qed.

Lemma hall_neighbors_mono (A A' : {set L}) (B : {set R}) :
  A \subset A' -> hall_neighbors A B \subset hall_neighbors A' B.
Proof.
move/subsetP=> AA'; apply/subsetP=> y.
rewrite !inE => /andP [By /existsP [x /andP [Ax e]]].
by apply/andP; split=> //; apply/existsP; exists x; rewrite AA'.
Qed.

Lemma hall_neighbors_union A A' B :
  hall_neighbors (A :|: A') B = hall_neighbors A B :|: hall_neighbors A' B.
Proof.
apply/setP=> y; rewrite !inE; apply/idP/idP.
  move=> /andP [By /existsP [x /andP [Ax e]]].
  move: Ax; rewrite inE => /orP [Ax|Ax]; [apply/orP; left|apply/orP; right];
    by apply/andP; split=> //; apply/existsP; exists x; rewrite Ax.
move=> /orP [/andP [By /existsP [x /andP [Ax e]]]|
             /andP [By /existsP [x /andP [Ax e]]]];
  by apply/andP; split=> //; apply/existsP; exists x; rewrite inE Ax ?orbT.
Qed.

Lemma hall_neighbors_cut A B C :
  hall_neighbors A (B :\: C) = hall_neighbors A B :\: C.
Proof. by apply/setP=> y; rewrite !inE; case: (y \in C); case: (y \in B). Qed.

Lemma hall_neighbors_restrict (A : {set L}) (B C : {set R}) :
  C \subset B -> hall_neighbors A B \subset C ->
  hall_neighbors A C = hall_neighbors A B.
Proof.
move/subsetP=> CB /subsetP NC; apply/setP=> y; apply/idP/idP.
  by rewrite !inE => /andP [Cy e]; rewrite CB.
move=> Ny; have Cy := NC _ Ny.
by move: Ny; rewrite !inE Cy => /andP [].
Qed.

Lemma hall_matching_glue (A D : {set L}) (B C : {set R}) f g :
  C \subset B -> hall_matching D C f -> hall_matching (A :\: D) (B :\: C) g ->
  hall_matching A B (fun x => if x \in D then f x else g x).
Proof.
move/subsetP=> CB [f_on f_inj] [g_on g_inj].
have outside x : x \in A -> x \notin D -> x \in A :\: D.
  by move=> Ax Dx; rewrite inE Dx Ax.
split.
  move=> x Ax; case Dx: (x \in D).
    have [y [Cy e fy]] := f_on x Dx.
    by exists y; split=> //; apply: CB.
  have [y [Cy e gy]] := g_on x (outside x Ax (negbT Dx)).
  by move: Cy; rewrite inE => /andP [_ By]; exists y.
move=> x z Ax Az; case Dx: (x \in D); case Dz: (z \in D).
- exact: f_inj Dx Dz.
- have [y [Cy _ ->]] := f_on x Dx.
  have [w [Cw _ ->]] := g_on z (outside z Az (negbT Dz)).
  by move: Cw; rewrite inE => /andP [Cw _] [eq]; subst w; rewrite Cy in Cw.
- have [y [Cy _ ->]] := f_on z Dz.
  have [w [Cw _ ->]] := g_on x (outside x Ax (negbT Dx)).
  by move: Cw; rewrite inE => /andP [Cw _] [eq]; subst w; rewrite Cy in Cw.
- exact: g_inj (outside x Ax (negbT Dx)) (outside z Az (negbT Dz)).
Qed.

Lemma hall_condition_of_matching A B f :
  hall_matching A B f ->
  forall X : {set L}, X \subset A -> #|X| <= #|hall_neighbors X B|.
Proof.
move=> [f_on f_inj] X /subsetP XA.
have inject_X : {in X &, injective f}.
  by move=> x z Xx Xz; apply: f_inj; apply: XA.
have image_sub : f @: X \subset Some @: hall_neighbors X B.
  apply/subsetP=> w /imsetP [x Xx ->].
  have [y [By e ->]] := f_on x (XA x Xx).
  apply/imsetP; exists y=> //; rewrite inE By.
  by apply/existsP; exists x; rewrite Xx.
have Some_inj : injective (@Some R) by move=> y z [].
by move: (subset_leq_card image_sub);
  rewrite (card_in_imset inject_X) (card_imset (hall_neighbors X B) Some_inj).
Qed.

Lemma hall_matching_of_condition (A : {set L}) (B : {set R}) :
  (forall X : {set L}, X \subset A -> #|X| <= #|hall_neighbors X B|) ->
  exists f, hall_matching A B f.
Proof.
suffices general : forall k (D : {set L}) (E : {set R}), #|D| = k ->
    (forall X : {set L}, X \subset D -> #|X| <= #|hall_neighbors X E|) ->
    exists f, hall_matching D E f.
  by move=> H; exact: (general _ A B erefl H).
clear A B; move=> k; elim/ltn_ind: k=> k IH A B cardA H.
have [->|[a Aa]] := set_0Vmem A.
  by exists (fun _ => None); split; [move=> x; rewrite inE | move=> x z; rewrite inE].
case: (boolP [exists C : {set L}, (C != set0) && (C \proper A) &&
    (#|hall_neighbors C B| == #|C|)]) => [/existsP [C /andP [/andP [C0 CA] tight]]|strict].
  move/eqP: tight=> tight.
  move: CA; rewrite properEcard => /andP [CA' Clt].
  pose N := hall_neighbors C B.
  have NB : N \subset B := hall_neighbors_sub C B.
  have cardC : #|C| < k by rewrite -cardA.
  have hallC (X : {set L}) : X \subset C -> #|X| <= #|hall_neighbors X N|.
    move=> XC.
    by rewrite (hall_neighbors_restrict NB (hall_neighbors_mono B XC));
      apply: H (subset_trans XC CA').
  have Cpos : 0 < #|C| by rewrite card_gt0; exact: C0.
  have cardRest : #|A :\: C| < k.
    by rewrite -cardA (cardsDS CA') ltn_subrL Cpos (ltn_trans Cpos Clt).
  have hallRest (X : {set L}) : X \subset A :\: C -> #|X| <= #|hall_neighbors X (B :\: N)|.
    rewrite subsetD => /andP [XA disj].
    have union_A : X :|: C \subset A by rewrite subUset XA CA'.
    have bound := H (X :|: C) union_A.
    have disjointX : X :&: C = set0 by apply/eqP; rewrite setI_eq0.
    have NN : N \subset hall_neighbors X B :|: N := subsetUr _ _.
    have union_cut : (hall_neighbors X B :|: N) :\: N = hall_neighbors X B :\: N.
      by rewrite setDUl setDv setU0.
    have cut_card : #|hall_neighbors X B :\: N| =
        #|hall_neighbors X B :|: N| - #|N| by rewrite -union_cut (cardsDS NN).
    rewrite hall_neighbors_cut cut_card.
    rewrite leq_subRL; last exact: subset_leq_card NN.
    by rewrite (addnC #|N|) /N tight; move: bound;
      rewrite cardsU disjointX cards0 subn0 hall_neighbors_union.
  have [f fm] := IH _ cardC C N erefl hallC.
  have [g gm] := IH _ cardRest (A :\: C) (B :\: N) erefl hallRest.
  by eexists; exact: hall_matching_glue NB fm gm.
have adjacent_a : 0 < #|hall_neighbors [set a] B|.
  have singleA : [set a] \subset A by rewrite sub1set.
  by apply: leq_trans (H _ singleA); rewrite cards1.
move: adjacent_a; rewrite card_gt0 => /set0Pn [b].
rewrite !inE => /andP [Bb /existsP [x /andP [xa adj]]].
move: xa; rewrite ?inE => /eqP xa; subst x.
have smaller : #|A :\ a| < k by rewrite -cardA (cardsD1 a A) Aa.
have hall_delete (X : {set L}) : X \subset A :\ a -> #|X| <= #|hall_neighbors X (B :\ b)|.
  move=> XD.
  have [->|[z Xz]] := set_0Vmem X; first by rewrite cards0.
  have XA := subset_trans XD (subsetDl _ _).
  have a_not_X : a \notin X by move/subsetD1P: XD=> [].
  have Xneq : X != A by apply/eqP=> eq; rewrite eq Aa in a_not_X.
  have XP : X \proper A by rewrite properEneq Xneq XA.
  have X0 : X != set0 by apply/set0Pn; exists z.
  have not_tight : #|X| != #|hall_neighbors X B|.
    apply/eqP=> equal; move/negP: strict; apply; apply/existsP.
    by exists X; rewrite X0 XP equal eqxx.
  have greater : #|X| < #|hall_neighbors X B| by rewrite ltn_neqAle not_tight H.
  rewrite hall_neighbors_cut.
  move: greater; rewrite (cardsD1 b (hall_neighbors X B)).
  by case: (b \in hall_neighbors X B); [done|exact: ltnW].
have [g gm] := IH _ smaller (A :\ a) (B :\ b) erefl hall_delete.
have singleB : [set b] \subset B by rewrite sub1set.
have fm : hall_matching [set a] [set b] (fun _ => Some b).
  split.
    by move=> x; rewrite inE => /eqP ->; exists b; rewrite inE eqxx.
  by move=> x z; rewrite !inE => /eqP -> /eqP ->.
by eexists; exact: hall_matching_glue singleB fm gm.
Qed.

(** Theorem 1.1.3. A matching covers the left side precisely when each
    subset of that side has at least as many right neighbours. *)
Theorem lovasz_plummer_1_1_3 (A : {set L}) (B : {set R}) :
  (exists f, hall_matching A B f) <->
  forall X : {set L}, X \subset A -> #|X| <= #|hall_neighbors X B|.
Proof.
by split; [move=> [f mf]; exact: hall_condition_of_matching mf |
           exact: hall_matching_of_condition].
Qed.
End Hall.
