(** Federer (1969), 4.1.29, p. 387, separability assertion:
    choose actual members of an arbitrary class from finite rational
    descriptions of their compact scalar coordinates. The countable
    descriptions are those already proved for 2.5.20, p. 114.
    This supporting lemma derives a single countable approximating
    family. Its later L1 application must derive the coordinate map
    and its norm bound from the original fields and their supports. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals topology.
From Federer Require Import CountableOpenBaseUP CompactFunctionSpaceUP
  CompactFunctionSpaceLaws CompactFunctionCountableCells.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_coordinate_countable_approximation]:
    finite scalar coordinates on a compact space provide countably
    many actual representatives for the controlled original distance,
    supporting 4.1.29, p. 387. The class need not be nonempty,
    closed or linear. Empty coordinate families and zero bounds are
    retained. No separability of the original class is assumed. *)
Theorem compact_coordinate_countable_approximation
    (R : realType) (V : lmodType R) (N : V -> R) (Q : set V)
    (Y : topologicalType) (E : lmodType R) (ev : E -> Y -> R)
    (hE : is_compact_function_space ev) (B : nat -> set Y)
    (hY : compact (@setT Y)) (hB : is_countable_open_base B)
    d (coordinate : V -> 'I_d -> E) (c : R) (hC : 0<=c)
    (hControl : forall v w, Q v -> Q w -> forall delta : R,
      0<=delta ->
      (forall i, compact_function_norm ev
        (coordinate v i-coordinate w i)<=delta) -> N (v-w)<=c*delta) :
  exists A : set V, countable A /\ A `<=` Q /\
    forall v, Q v -> forall epsilon : R, 0<epsilon ->
      exists w, A w /\ N (v-w)<epsilon.
Proof.
pose J := [the countType of {ffun 'I_d -> seq (nat*rat*rat)}].
pose Cell (j : J) (v : V) := forall i,
  @compact_function_interval_cell R Y E ev B (j i) (coordinate v i).
pose Codes : set J := [set j | exists v, Q v /\ Cell j v].
have hChoice (j : J) : exists v : V, Codes j -> Q v /\ Cell j v.
  case: (pselect (Codes j))=> [[v hv]|hNone].
  - by exists v.
  - exists 0=> hCode; exact: False_ind _ (hNone hCode).
pose pick j := projT1 (cid (@hChoice j)).
have hPick j := projT2 (cid (@hChoice j)).
exists (pick @` Codes); split.
- apply: sub_countable (card_image_le pick Codes) _; exact: countableP.
split.
- move=> w [j hj <-]; exact: (@hPick j hj).1.
move=> v hv epsilon hEpsilon.
have hCOne : 0<c+1.
  apply: (lt_le_trans (@ltr01 R)); by rewrite lerDr.
pose delta := epsilon/(c+1).
have hDelta : 0<delta := divr_gt0 hEpsilon hCOne.
have hCover i := @compact_function_interval_cell_cover R Y E ev B hE hB
  (coordinate v i) delta hY hDelta.
pose code := [ffun i : 'I_d => projT1 (cid (@hCover i))].
have hData i :
    (forall y, exists j, j \in code i /\ B j.1.1 y) /\
    (forall j, j \in code i -> ratr j.2-ratr j.1.2<delta) /\
    @compact_function_interval_cell R Y E ev B (code i) (coordinate v i).
  rewrite /code ffunE; exact: (projT2 (cid (@hCover i))).
have hCode : Codes code.
  exists v; split; first exact: hv.
  move=> i; exact: (@hData i).2.2.
have hCoordinates i : compact_function_norm ev
    (coordinate v i-coordinate (pick code) i)<=delta.
  exact: (@compact_function_same_cell_norm_bound R Y E ev B hE (code i)
    (coordinate v i) (coordinate (pick code) i) delta (ltW hDelta)
    (@hData i).1 (fun j hj => ltW ((@hData i).2.1 j hj))
    (@hData i).2.2 ((@hPick code hCode).2 i)).
have hBound := @hControl v (pick code) hv (@hPick code hCode).1
  delta (ltW hDelta) hCoordinates.
have hEndpoint : (c+1)*delta=epsilon.
  by rewrite /delta mulrC divfK ?gt_eqF.
have hStrict : c*delta<epsilon.
  by rewrite -hEndpoint mulrDl mul1r ltrDl.
exists (pick code); split; first by exists code.
exact: (le_lt_trans hBound hStrict).
Qed.
