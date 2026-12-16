(** OpenAI (2026), Lemma 5.1. Exceptional sets in the projected patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureHull
  BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic CommonBorelHulls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section ExcessHull.
Variables (R : realType) (X : topologicalType).
Variables (H P : set X -> \bar R) (a : R).
Hypotheses (mh : is_measure H) (bh : is_borel_regular_measure H)
  (mp : is_measure P) (bp : is_borel_regular_measure P).

(** Source for [aer_excess_exceptional]: blueprint ex:bottom.
    The charge P pays at least a per unit H on every
    Borel subset of the exceptional set. *)
Definition aer_excess_exceptional (S : set X) :=
  forall B, borel_set B -> B `<=` S -> a%:E * H B <= P B.

(** Source for [aer_excess_hull]: blueprint ex:bottom,
    eq:ex:bottom-density. The set A of points admitting
    a high-tilt lift may be an arbitrary projection. A
    Borel hull with the same H measure suffices. *)
Lemma aer_excess_hull (K A : set X) :
    borel_set K -> H K < +oo -> A `<=` K ->
    (forall B, B `<=` A -> a%:E * H B <= P B) ->
    exists S, [ /\ borel_set S, A `<=` S, S `<=` K & aer_excess_exceptional S ].
Proof.
move=> bk fk ak pay.
have [S [bs [inc [sk [eqn _]]]]] :=
  @common_borel_hull_inside R X H H K A mh mh bh bh bk ak.
have hull := measure_hull_of_finite_equal_measure mh inc
  (borel_regular_borel_measurable mh bh bs) eqn (le_lt_trans (measure_mono mh ak) fk).
exists S; split=> // B bb sub.
have e := measure_hull_test hull (borel_regular_borel_measurable mh bh bb).
rewrite (setIidl sub) in e; rewrite -e.
exact (le_trans (pay _ (@subIsetr X B A)) (measure_mono mp (@subIsetl X B A))).
Qed.

(** Source for [aer_excess_exceptional_union]: blueprint
    ex:bottom. Join the count and tilt exceptions by
    splitting the test set at the count exception. *)
Lemma aer_excess_exceptional_union (A B : set X) :
    borel_set A -> borel_set B ->
    aer_excess_exceptional A -> aer_excess_exceptional B ->
    borel_set (A `|` B) /\ aer_excess_exceptional (A `|` B).
Proof.
move=> ba bb pa pb.
split; first exact (borel_family_binary_union (borel_sets_family X) ba bb).
move=> C bc sub.
have ca := borel_family_binary_intersection (borel_sets_family X) bc ba.
have cb := borel_family_difference (borel_sets_family X) bc ba.
have left := pa _ ca (@subIsetr X C A).
have right := pb _ cb (ltac:(by move=> x [cx out]; case: (sub x cx)=> //)).
rewrite (borel_regular_borel_measurable mh bh ba C)
  (borel_regular_borel_measurable mp bp ba C)
  (ge0_muleDr _ (measure_nonnegative mh _) (measure_nonnegative mh _)).
exact (leeD left right).
Qed.

(** Source for [aer_excess_exceptional_subsets]: blueprint
    ex:bottom. Testing a lower bound on Borel sets also
    bounds the measure of an arbitrary subset. *)
Lemma aer_excess_exceptional_subsets (A : set X) :
    borel_set A -> aer_excess_exceptional A ->
    forall B, B `<=` A -> a%:E * H B <= P B.
Proof.
move=> ba pay B sub.
have [C [bc [_ [ca [h p]]]]] :=
  @common_borel_hull_inside R X H P A B mh mp bh bp ba sub.
by rewrite h p; exact (pay _ bc ca).
Qed.
End ExcessHull.
