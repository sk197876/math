(** Isakov (1987), proof of Theorem 1, pp. 281–282.
    Choose the radii uniformly at each prescribed error
    level while keeping the measure of the nested sets
    above a fixed bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureCountableClosure MeasureContinuityBelow MeasureContinuityAbove ExtendedRealOrderLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section UniformGoodSets.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Variables (A : set X) (P : nat -> nat -> set X).

Theorem isakov_1_uniform_good_sets (c : \bar R) :
  is_measure mu -> measure_measurable mu A -> mu A < +oo -> c < mu A ->
  (forall j n, measure_measurable mu (P j n)) ->
  (forall j n m, (n <= m)%N -> P j n `<=` P j m) ->
  (forall j, \bigcup_n P j n = A) ->
  exists (S : set X) (N : nat -> nat),
    [ /\ measure_measurable mu S, S `<=` A, c <= mu S,
       (forall j, (N j < N j.+1)%N) &
       forall j, S `<=` P j (N j) ].
Proof.
move=> is_mu measurable_A finite_A c_A measurable_P increasing_P cover_P.
pose admissible D := measure_measurable mu D /\ D `<=` A /\ c < mu D.
have selection (j : nat) (D : set X) : exists n : nat,
    admissible D -> forall m, (n <= m)%N -> c < mu (D `&` P j m).
  case: (pselect (admissible D))=> [[measurable_D [D_A c_D]]|bad]; last by exists 0%N.
  have measurable_stage n : measure_measurable mu (D `&` P j n).
    exact: (@measure_measurable_intersection R X mu is_mu D (P j n) measurable_D (measurable_P j n)).
  have increasing_stage n m : (n <= m)%N -> (D `&` P j n) `<=` (D `&` P j m).
    by move=> nm x [Dx Px]; split=> //; exact: (@increasing_P j n m nm x Px).
  have cover_stage : \bigcup_n (D `&` P j n) = D.
    by rewrite -setI_bigcupr cover_P (setIidl D_A).
  have converges := (@measure_continuity_below R X mu is_mu _ measurable_stage increasing_stage).2.
  rewrite cover_stage in converges.
  have [n good] := converges.1 c c_D.
  by exists n.
have chosen j : exists step : set X -> nat, forall D, admissible D ->
    forall m, (step D <= m)%N -> c < mu (D `&` P j m).
  have [pick works] := choice (fun D : set X => @selection j D).
  by exists pick.
have [step selected] := choice chosen.
pose state := fix state j : set X * nat :=
  if j is m.+1 then
    let D := (state m).1 in
    let n := maxn (state m).2.+1 (step m D) in
    (D `&` P m n, n)
  else (A, 0%N).
pose D j := (state j).1.
pose N j := (state j.+1).2.
have next j : D j.+1 = D j `&` P j (N j) by [].
have index_step j : (step j (D j) <= N j)%N.
  exact: leq_maxr.
have strictly_increasing j : (N j < N j.+1)%N.
  exact: leq_maxl.
have good j : admissible (D j).
  elim: j=> [|j ih].
  - split; first exact: measurable_A.
    split; last exact: c_A.
    by move=> x Ax.
  rewrite next; have [measurable_D [D_A _]] := ih.
  split; first exact: (@measure_measurable_intersection R X mu is_mu (D j) (P j (N j))
    measurable_D (measurable_P j (N j))).
  split; first by move=> x [Dx _]; exact: D_A x Dx.
  exact: (selected j (D j) ih (N j) (index_step j)).
have nested j m : (j <= m)%N -> D m `<=` D j.
  elim: m=> [|m ih].
  - by rewrite leqn0=> /eqP ->.
  - rewrite leq_eqVlt=> /orP [/eqP ->|jm]; first by move=> x Dx.
    by rewrite next; move=> x [Dx _]; exact: (ih jm x Dx).
pose S := \bigcap_j D j.
have measurable_S : measure_measurable mu S.
  exact: (@measure_measurable_countable_intersection R X nat mu is_mu setT D
    (countableP _) (fun j _ => (good j).1)).
have S_A : S `<=` A by move=> x Sx; exact: (Sx 0%N I).
have converges := (@measure_continuity_above R X mu is_mu D (fun j => (good j).1) nested finite_A).2.
have mass : c <= mu S.
  case: (leP c (mu S))=> // too_small.
  have [j below] := converges.2 c too_small.
  by move: (lt_trans (good j).2.2 (below j (leqnn j))); rewrite ltxx.
exists S, N; split=> // j x Sx.
have inside := Sx j.+1 I.
by rewrite next in inside; exact: inside.2.
Qed.

End UniformGoodSets.
