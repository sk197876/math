(** Federer (1969), 4.5.6, pp. 478–479. The top-dimensional
    characteristic limit, obtained from a mass Cauchy sequence, is
    again characteristic. The selected symmetric differences have
    summable masses, as in the subsequence argument of 2.3.10. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureCountableClosure MeasureIndexedCover NonnegativeSum
  CauchyIndexSelectionSealed CauchyIndexSelectionLaws
  GeometricErrorBudget GeometricErrorTailSum GeometricUniformTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Local Notation sd A B := ((A `\` B) `|` (B `\` A)).

(** Source for [gauss_green_characteristic_subsequence_limit]: the
    top-degree characteristic limit needed for 4.5.6, pp. 478–479.
    The sequence of sets is Cauchy in symmetric-difference mass.
    Some subsequence agrees off the decreasing unions of the late
    differences, giving a measurable limit within the fixed carrier. *)
Lemma gauss_green_characteristic_subsequence_limit (R : realType)
    (X : choiceType) (mu : set X -> \bar R) (E : nat -> set X)
    (K : set X) :
  is_measure mu -> (forall i, measure_measurable mu (E i)) ->
  (forall i, E i `<=` K) ->
  (forall e : R, (0 < e)%R -> exists J, forall i j,
    (J <= i)%N -> (J <= j)%N -> mu (sd (E i) (E j)) < e%:E) ->
  exists (s : nat -> nat) (A : set X),
    [ /\ (forall i, (s i < s i.+1)%N), measure_measurable mu A, A `<=` K &
      forall e : R, (0 < e)%R -> exists J, forall i, (J <= i)%N ->
        mu (sd (E (s i)) A) < e%:E ].
Proof.
move=> hm hE hK hCauchy.
pose budget := geometric_error_budget (2 : R).
pose d i j := mu (sd (E i) (E j)).
have hCut i := hCauchy (budget i)
  (geometric_error_budget_positive i (ltr0n R 2)).
pose s := @CauchyIndexSelection.value R d budget hCut.
have hs := @CauchyIndexSelection.laws R d budget hCut.
pose D i := sd (E (s i.+1)) (E (s i)).
pose I j := [set i : nat | (j <= i)%N].
pose A := \bigcup_j \bigcap_(i in I j) E (s i).
have hA : measure_measurable mu A.
  apply: (@measure_measurable_sequence_union R X mu hm
    (fun j => \bigcap_(i in I j) E (s i))) => j.
  exact: (@measure_measurable_countable_intersection R X [the choiceType of (nat
    : Type)]
    mu hm (I j) (fun i => E (s i)) (countableP _) (fun i _ => hE (s i))).
have hAK : A `<=` K.
  move=> x [j _ hj]; exact: (hK (s j) x (hj j (leqnn j))).
have hStable x j :
    ~ (\bigcup_(i in I j) D i) x -> forall i, (j <= i)%N ->
      (E (s i) x <-> E (s j) x).
  move=> hAway i hi.
  have hStep k : E (s (j+k)%N) x <-> E (s j) x.
    elim: k=> [|k IH]; first by rewrite addn0.
    have hD : ~ D (j+k)%N x.
      move=> hdx; apply: hAway; exists (j+k)%N => //.
      exact: leq_addr k j.
    rewrite addnS; split.
    - move=> hEi; apply: IH.1.
      apply: contrapT => hn; exact: hD (or_introl (conj hEi hn)).
    move=> hEj; have hEi := IH.2 hEj.
    apply: contrapT => hn; exact: hD (or_intror (conj hEi hn)).
  have e : (j + (i-j) = i)%N := subnKC hi.
  rewrite -e; exact: hStep.
have hCover j : sd (E (s j)) A `<=` \bigcup_(i in I j) D i.
  move=> x hx; apply: contrapT => hAway.
  have hSame : A x <-> E (s j) x.
    split.
    - move=> [k _ hk].
      apply: (hStable x j hAway (maxn j k) (leq_maxl j k)).1.
      exact: hk (maxn j k) (leq_maxr j k).
    - move=> hxj; exists j=> // i hi.
      exact: (hStable x j hAway i hi).2 hxj.
  by case: hx=> [[hx hn]|[hx hn]]; [exact: hn (hSame.2 hx)|exact: hn (hSame.1
    hx)].
have hBound j : mu (sd (E (s j)) A) <= (geometric_error_tail (2:R) j)%:E.
  apply: le_trans (@measure_indexed_cover R X [the choiceType of (nat : Type)]
    mu hm _ (I j) D (countableP _) (hCover j)) _.
  apply: le_trans _ (@geometric_error_tail_sum_bound R j).
  apply: nonnegative_sum_mono => i _.
  exact: ltW (cauchy_index_successive_bound hs i).
exists s, A; constructor; [exact hs.1 | exact hA | exact hAK |].
move=> e he.
have hHalf : (0 < (2:R)^-1 < 1)%R by
  apply/andP; split; [rewrite invr_gt0 ltr0n | rewrite invf_lt1 ?ltr1n].
have [j hj] := @geometric_uniform_tail R 2^-1 1 e hHalf ler01 he.
exists j => i hi; apply: le_lt_trans (hBound i) _.
rewrite lte_fin /geometric_error_tail divff ?pnatr_eq0 // mul1r.
by move: (hj i hi); rewrite mulr1.
Qed.
