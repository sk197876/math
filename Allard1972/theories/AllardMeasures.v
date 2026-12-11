(** Allard (1972), 2.6(1), printed p. 424; blueprint labels al:2.6(1)
    and rem:2.6(1). The original Allard definition is equivalent to
    Federer's measure and Borel regularity laws. The forward proof
    disjointifies Borel covers, expresses Allard's Borel-hull infimum as a
    countable-cover envelope, and compares a test set with its attained
    Borel hull. The converse is direct countable additivity on measurable
    sets. No metric or separability hypothesis is needed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality functions
  reals constructive_ereal topology.
From Federer Require Import NonnegativeSum NonnegativeSumSupport CountableCostEnumeration
  MeasureUP MeasureBasic MeasureSplit MeasureDisjointIntersectionSum
  TopologicalBorel BorelFamilyBasic BorelRegularMeasureUP BorelRegularisationUP BorelRegularisationAttainment
  CountableCoverEnvelopeUP CountableCoverEnvelopeLaws NonnegativeSumProduct
  SetSequenceDisjointification.
From Allard Require Import AllardMeasuresUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [allard_borel_sets]: supporting index type for Allard's
    Borel-cover infimum, 2.6(1), p. 424. This is the type of Borel subsets,
    not a measure constructed by choice. *)
Definition allard_borel_sets (R : realType) (X : topologicalType) : choiceType :=
  [the choiceType of set_type (@borel_set X)].

Section BorelCoverCost.
Variable R : realType.
Variable X : topologicalType.
Variable mu : set X -> \bar R.
Hypothesis hmu : is_allard_borel_regular_measure mu.

(** Source for [allard_disjointify_borel]: rem:2.6(1), p. 424: the
    increments B_n minus the union of the earlier members are Borel. *)
Lemma allard_disjointify_borel (B : nat -> set X) :
  (forall i, borel_set (B i)) -> forall n, borel_set (set_sequence_disjointify B n).
Proof.
move=> hB n.
apply: borel_set_difference; first exact: hB.
apply: borel_set_countable_union; last by move=> i _; exact: hB.
exact: finite_set_countable (finite_II n).
Qed.

(** Source for [allard_borel_sequence_subadditive]: rem:2.6(1), p. 424:
    disjointification of a Borel cover gives countable subadditivity on
    Borel sets. *)
Lemma allard_borel_sequence_subadditive (A : set X) (B : nat -> set X) :
  borel_set A -> (forall n, borel_set (B n)) -> A `<=` \bigcup_n B n ->
  mu A <= nonnegative_sum setT (fun n => mu (B n)).
Proof.
move=> hA hB hAB.
pose D := set_sequence_disjointify B.
have hD n : borel_set (D n) := allard_disjointify_borel hB n.
have hDU : borel_set (\bigcup_n D n).
  apply: borel_set_countable_union; first exact: countableP.
  by move=> n _; exact: hD.
have hAD : A `<=` \bigcup_n D n.
  by rewrite /D set_sequence_disjointify_union.
have hmono := allard_borel_mono hmu hA hDU hAD.
have hadd := allard_measure_disjoint_borel hmu setT hD
  (@set_sequence_disjointify_disjoint X B).
rewrite !setTI in hadd.
apply: le_trans hmono _; rewrite hadd; apply: nonnegative_sum_mono=> n _.
have hsub : D n `<=` B n by move=> x hx; exact: hx.1.
rewrite setTI.
exact: (@allard_borel_mono R X mu hmu (D n) (B n) (hD n) (hB n) hsub).
Qed.

(** Source for [allard_borel_family_subadditive]: rem:2.6(1), p. 424:
    countable Borel covers are subadditive. The zero-filled enumeration
    preserves the numerical sum and does not repeat a nonempty member. *)
Lemma allard_borel_family_subadditive (A : set X) (G : set (set X)) :
  countable G -> borel_set A -> (forall B, G B -> borel_set B) ->
  A `<=` \bigcup_(B in G) B -> mu A <= nonnegative_sum G mu.
Proof.
move=> hG hA hGB hAG.
have [u [hu [honto hsum]]] := @countable_zero_cost_enumeration R (set X) G mu set0
  hG (allard_measure_empty hmu) (fun B _ => allard_measure_nonnegative hmu B).
have hBu n : borel_set (u n).
  case: (hu n)=> hun; first exact: hGB.
  by rewrite hun; exact: open_borel_set open0.
have hAu : A `<=` \bigcup_n u n.
  move=> x hx; have [B hB hxB] := hAG x hx.
  have [n hn] := honto B hB; exists n; first exact Logic.I.
  by rewrite hn.
have he := allard_borel_sequence_subadditive hA hBu hAu.
by rewrite hsum in he.
Qed.

(** Source for [allard_borel_cover_envelope]: rem:2.6(1), p. 424:
    Allard's one-set Borel infimum is the infimum over all countable covers
    by Borel sets. A singleton cover gives the reverse comparison. *)
Lemma allard_borel_cover_envelope :
  is_countable_cover_envelope
    (fun j : allard_borel_sets R X => val j) (fun j => mu (val j)) mu.
Proof.
constructor.
- move=> A G hG hAG.
  have hGB (j : allard_borel_sets R X) : G j -> borel_set (val j).
    by move=> _; exact: set_valP.
  have hGU : borel_set (\bigcup_(j in G) val j).
    apply: borel_set_countable_union hG hGB.
  pose F := (fun j : allard_borel_sets R X => val j) @` G.
  have hFC : countable F := sub_countable (card_image_le (fun j : allard_borel_sets R X => val j) G) hG.
  have hFB B : F B -> borel_set B by move=> [j hj <-]; exact: set_valP.
  have hcover : (\bigcup_(j in G) val j) `<=` \bigcup_(B in F) B.
    move=> x [j hj hx]; exists (val j); last exact: hx.
    by exists j.
  have he := allard_borel_family_subadditive hFC hGU hFB hcover.
  have hFSum : nonnegative_sum F mu = nonnegative_sum G (fun j => mu (val j)).
    apply: nonnegative_sum_injective_image.
    - by move=> x y _ _ hxy; exact: val_inj hxy.
    - by move=> x _; exact: (@allard_measure_nonnegative R X mu hmu (val x)).
  rewrite hFSum in he.
  apply: le_trans (@borel_regularisation_lower R X mu mu
    (allard_measure_borel_infimum hmu) A _ hAG hGU) he.
- move=> A b hb; apply: (borel_regularisation_greatest (allard_measure_borel_infimum hmu)).
  move=> B hAB hB.
  pose j : allard_borel_sets R X := @exist _ (fun C : set X => C \in [set C | borel_set C])
    B (mem_set hB).
  have hcover : A `<=` \bigcup_(k in [set j]) val k.
    move=> x hx; exists j; first by []; exact: hAB x hx.
  have hh := hb [set j] (countable1 j) hcover.
  have hs : nonnegative_sum [set j] (fun k : allard_borel_sets R X => mu (val k)) = mu B.
    exact: (nonnegative_sum_singleton (allard_measure_nonnegative hmu B)).
  by rewrite hs in hh.
Qed.

(** Source for [allard_2_6_1_measure]: rem:2.6(1), p. 424: an Allard Borel
    regular measure satisfies Federer's measure laws of 2.1.2. *)
Theorem allard_2_6_1_measure : is_measure mu.
Proof.
apply: (@countable_cover_envelope_is_measure R X (allard_borel_sets R X)
  (fun j => val j) (fun j => mu (val j)) mu allard_borel_cover_envelope).
by move=> j; exact: (@allard_measure_nonnegative R X mu hmu (val j)).
Qed.

(** Source for [allard_2_6_1_borel_measurable]: rem:2.6(1), p. 424:
    every Borel set is measurable. If C is a Borel hull of A of equal
    measure, the two pieces of C control the two pieces of A, and Allard's
    additivity splits C exactly. *)
Lemma allard_2_6_1_borel_measurable (B : set X) :
  borel_set B -> measure_measurable mu B.
Proof.
move=> hB A.
have hm := allard_2_6_1_measure.
have [C [hAC [hC hvalue]]] := borel_regularisation_attained hm
  (allard_measure_borel_infimum hmu) A.
have hCB : borel_set (C `&` B) := borel_family_binary_intersection (borel_sets_family X) hC hB.
have hCB' : borel_set (C `\` B) := borel_set_difference hC hB.
have hdis : forall x, (C `&` B) x -> (C `\` B) x -> False.
  by move=> x [_ hxB] [_ hnB]; exact: hnB hxB.
have he := allard_borel_disjoint_union hmu C hCB hCB' hdis.
have hsplit : C `&` ((C `&` B) `|` (C `\` B)) = C.
  apply/seteqP; split=> x; first by move=> [hxC _].
  move=> hxC; split=> //; case: (pselect (B x))=> hxB.
  - by left.
  - by right.
rewrite hsplit in he.
apply/eqP; rewrite eq_le (measure_split_upper hm) /=.
rewrite hvalue he; apply: leeD.
- have hsub : A `&` B `<=` C `&` (C `&` B).
    rewrite setIA setIid; exact: (@setSI X B A C hAC).
  exact: (@measure_mono R X mu hm (A `&` B) (C `&` (C `&` B)) hsub).
- have hsub : A `\` B `<=` C `&` (C `\` B).
    rewrite (setIidr (@subDsetl X C B)).
    exact: (setDSS hAC (subset_refl _)).
  apply: (@measure_mono R X mu hm); exact: hsub.
Qed.

(** Source for [allard_2_6_1_forward]: rem:2.6(1), p. 424: Allard's Borel
    regular measures are Federer's Borel regular measures of 2.2.3. *)
Theorem allard_2_6_1_forward :
  is_measure mu /\ is_borel_regular_measure mu.
Proof.
split; first exact: allard_2_6_1_measure.
have hm := allard_2_6_1_measure.
constructor.
- move=> U hU; apply: allard_2_6_1_borel_measurable; exact: open_borel_set hU.
- move=> A; exact: borel_regularisation_attained hm (allard_measure_borel_infimum hmu) A.
Qed.

End BorelCoverCost.

(** Source for [allard_2_6_1_backward]: rem:2.6(1), p. 424: a Federer Borel
    regular measure satisfies Allard's original conditions. The arbitrary
    test set in the additivity formula needs no measurability hypothesis. *)
Theorem allard_2_6_1_backward (R : realType) (X : topologicalType)
    (mu : set X -> \bar R) :
  is_measure mu -> is_borel_regular_measure mu -> is_allard_borel_regular_measure mu.
Proof.
move=> hm hr; constructor.
- exact: measure_nonnegative.
- exact: measure_empty.
- move=> A B hB hd.
  have hmB n : measure_measurable mu (B n).
    exact: (@borel_regular_borel_measurable R X mu hm hr (B n) (hB n)).
  have h := @measure_disjoint_union_intersection_sum R X mu B hm hmB hd A.
  rewrite -[A `&` \bigcup_i B i]setIC h; apply: nonnegative_sum_ext=> i _.
  by rewrite setIC.
- constructor.
  + move=> A B hAB _; exact: (@measure_mono R X mu hm A B hAB).
  + move=> A c hc; have [B [hAB [hB hvalue]]] := borel_regular_cover hr A.
    by rewrite hvalue; exact: hc B hAB hB.
Qed.

(** Source for [allard_2_6_1]: rem:2.6(1), p. 424: equivalence of the two
    definitions of a Borel regular measure. *)
Theorem allard_2_6_1 (R : realType) (X : topologicalType) (mu : set X -> \bar R) :
  is_allard_borel_regular_measure mu <-> is_measure mu /\ is_borel_regular_measure mu.
Proof.
split; first by move=> h; exact: allard_2_6_1_forward.
by move=> h; exact: (allard_2_6_1_backward h.1 h.2).
Qed.
