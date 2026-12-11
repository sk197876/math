(** Allard (1972), 2.6(2), printed p. 425; blueprint al:2.6(2) and
    rem:2.6(2).  An Allard Radon measure is an Allard Borel regular measure
    finite on compact sets.  On a locally compact separable metric space this
    is equivalent to Federer's is_measure and is_radon_measure of 2.2.5.  The
    weak topology and assertions 2.6(2)(a)–(d) are outside the scope of this
    file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality functions
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic BorelRegularMeasureUP RadonMeasureUP
  RadonBorelRegularity CountableOpenBaseUP CountableBaseLindelof CountableDefaultEnumeration
  SeparableMetricBaseSealed CountableLocalFiniteMetricRadon.
From Allard Require Import AllardMeasuresUP AllardMeasures.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section AllardRadonDefinition.
Variable R : realType.
Variable X : topologicalType.
Implicit Types mu : set X -> \bar R.

(** Source for [is_allard_radon_measure]: Allard 2.6(2), p. 425: "A Radon
    measure on X is a Borel regular measure mu on X with mu(K) < infinity for
    every compact subset K of X."  Borel regularity has the original meaning
    of 2.6(1), as formalised in AllardMeasuresUP. Definition. *)
Record is_allard_radon_measure mu : Prop := {
  (** Source for [allard_radon_borel_regular]: Allard 2.6(2), p. 425:
      the measure is Borel regular in the sense of Allard 2.6(1). *)
  allard_radon_borel_regular : is_allard_borel_regular_measure mu;
  (** Source for [allard_radon_compact_finite]: Allard 2.6(2), p. 425:
      every compact set has finite measure. *)
  allard_radon_compact_finite : forall K, compact K -> mu K < +oo
}.

(** Source for [allard_2_6_2_federer_to_allard]: blueprint rem:2.6(2):
    every Radon measure in Federer's sense is Borel regular and finite on
    compact sets, hence is a Radon measure in Allard's sense.  The countable
    base and compact-exhaustion arguments are not needed in this direction. *)
Theorem allard_2_6_2_federer_to_allard mu :
  is_measure mu -> is_radon_measure mu -> is_allard_radon_measure mu.
Proof.
move=> hm hr; constructor.
- apply: (allard_2_6_1_backward hm).
  exact: (radon_borel_regular hm hr).
- move=> K hK; exact: (radon_compact_finite hr hK).
Qed.

End AllardRadonDefinition.

Section SeparableCompactOpenCover.
Variable R : realType.
Variable X : metricType R.
Variable D : set X.

(** Source for [separable_locally_compact_compact_open_cover]: blueprint
    rem:2.6(2): a locally compact separable metric space has a countable
    compact cover and a countable open cover with compact supersets.  The
    proof retains each member of the countable basic subcover together with
    its compact neighbourhood. *)
Lemma separable_locally_compact_compact_open_cover :
  countable D -> dense D -> locally_compact [set: X] ->
  exists C W : nat -> set X,
    (forall n, compact (C n)) /\
    (forall n, open (W n) /\ W n `<=` C n) /\
    [set: X] `<=` \bigcup_n C n /\ [set: X] `<=` \bigcup_n W n.
Proof.
move=> hDc hDd hLocal.
pose U := @SeparableMetricBase.value R X D hDc hDd.
have hU : is_countable_open_base U := @SeparableMetricBase.laws R X D hDc hDd.
have hNbhd (x : X) : exists2 V, open V /\ V x & exists K, compact K /\ V `<=` K.
  have [K hN [hK hKclosed]] := hLocal x Logic.I.
  rewrite withinET in hN.
  move: hN; rewrite nbhsE=> -[W [hWo hWx] hWK].
  by exists W=> //; exists K.
pose Q : set (set X) := [set V | open V /\ exists K, compact K /\ V `<=` K].
have hCover : [set: X] `<=` \bigcup_(V in Q) V.
  move=> x _; have [V [hVo hVx] [K [hK hVK]]] := hNbhd x.
  by exists V=> //; split=> //; exists K.
have [G [hGQ [hG hGCover]]] := @countable_base_open_subcover X U [set: X] Q hU
  (fun V hV => hV.1) hCover.
have hQ0 : Q set0.
  split; first exact: open0.
  by exists set0; split; [exact: compact0 | exact: sub0set].
have [u [hu hEnum]] := countable_default_enumeration set0 hG.
have hQu (n : nat) : Q (u n).
  case: (hu n)=> [hn|->]; last exact: hQ0.
  exact: hGQ hn.
have hKn (n : nat) : exists K, compact K /\ u n `<=` K := (hQu n).2.
pose C n := projT1 (cid (hKn n)).
have hC n := projT2 (cid (hKn n)).
pose W := u.
have hWC n : W n `<=` C n := (hC n).2.
have hW (n : nat) : open (W n) := (hQu n).1.
have hWCover : [set: X] `<=` \bigcup_n W n.
  move=> x hx; have [V hVG hxV] := hGCover x hx.
  have [n hn] := hEnum V hVG.
  exists n; first exact Logic.I.
  by rewrite /W hn.
exists C,W; split; first by move=> n; exact: (hC n).1.
split; first by move=> n; split; [exact: hW | exact: hWC].
split=> // x hx; have [n _ hn] := hWCover x hx.
by exists n=> //; apply: hWC.
Qed.

End SeparableCompactOpenCover.

Section AllardRadonEquivalence.
Variable R : realType.
Variable X : metricType R.
Variable D : set X.
Variable mu : set X -> \bar R.

(** Source for [allard_2_6_2_allard_to_federer]: blueprint rem:2.6(2):
    Allard Borel regularity and finiteness on compact sets imply Federer's
    Radon laws on a locally compact separable metric space.  The proof applies
    the public countable local-finiteness criterion to the two covers from
    [separable_locally_compact_compact_open_cover]. *)
Theorem allard_2_6_2_allard_to_federer :
  countable D -> dense D -> locally_compact [set: X] ->
  is_allard_radon_measure mu -> is_measure mu /\ is_radon_measure mu.
Proof.
move=> hDc hDd hLocal hmu.
have hBorel := allard_radon_borel_regular hmu.
have hb := allard_2_6_1_forward hBorel.
split; first exact: hb.1.
have [C [W [hC [hW [hCoverC hCoverW]]]]] :=
  @separable_locally_compact_compact_open_cover R X D hDc hDd hLocal.
have hFinite : forall K, compact K -> mu K < +oo := allard_radon_compact_finite hmu.
have hWF n : open (W n) /\ mu (W n) < +oo.
  have hmono := @measure_mono R X mu hb.1 (W n) (C n) (hW n).2.
  exact: conj (hW n).1 (le_lt_trans hmono (hFinite (C n) (hC n))).
exact: (@countable_locally_finite_metric_radon R X mu C W hb.1 hb.2 hLocal
  hFinite hC hCoverC hWF hCoverW).
Qed.

(** Source for [allard_2_6_2]: Allard 2.6(2), p. 425, and blueprint
    rem:2.6(2): on a locally compact separable metric space, an Allard Radon
    measure is exactly a measure which is Radon in Federer's sense of 2.2.5. *)
Theorem allard_2_6_2 :
  countable D -> dense D -> locally_compact [set: X] ->
  is_allard_radon_measure mu <-> is_measure mu /\ is_radon_measure mu.
Proof.
move=> hDc hDd hLocal; split.
- exact: (allard_2_6_2_allard_to_federer hDc hDd hLocal).
- by move=> [hm hr]; exact: (allard_2_6_2_federer_to_allard hm hr).
Qed.

End AllardRadonEquivalence.
