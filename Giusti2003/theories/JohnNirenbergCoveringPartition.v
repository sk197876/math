(** Giusti (2003), Lemma 2.3, (2.28), p. 58.
    Extend the prescribed finite disjoint cubes to a countable
    partition by filling their open complement. The omitted faces
    have zero measure, so the resulting partition covers almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic.
From Giusti2003 Require Import CalderonZygmundCubes.
From Giusti2003 Require Import JohnNirenbergCubes JohnNirenbergCubeBoundary
  JohnNirenbergOpenPartition JohnNirenbergPartitionBudget JohnNirenbergPartitionExtension.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoveringPartition.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IC := (nat * {ffun 'I_n -> nat})%type.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation root := (giusti_calderon_zygmund_domain corner side).
Local Notation S := (giusti_jn_cube root).
Local Notation Q := (@giusti_jn_cube_domain R n root).
Local Notation C := (@giusti_jn_closed_cube R n root).

Theorem giusti_2_3_extend_cube_partition (s : seq S) :
  pairwise (giusti_jn_disjoint_cells Q) s ->
  exists D : set S, countable D /\ (forall i, i \in s -> D i) /\
    (forall i, D i -> Q i `<=` root) /\
    (forall i j x, D i -> D j -> Q i x -> Q j x -> i = j) /\
    measure_almost_everywhere Leb [set x | root x -> (\bigcup_(i in D) Q i) x].
Proof.
move=> hPair.
have hOriginal (t : seq S) : pairwise (giusti_jn_disjoint_cells Q) t ->
    forall a b x, a \in t -> b \in t -> Q a x -> Q b x -> a = b.
  elim: t=> [|c t IH] //= /andP [hAll hD] a b x.
  rewrite !in_cons=> /orP [/eqP ->|ha] /orP [/eqP ->|hb] hXa hXb //.
  - exfalso; have /asboolP hSep := allP hAll b hb.
    exact: hSep x hXa hXb.
  - exfalso; have /asboolP hSep := allP hAll a ha.
    exact: hSep x hXb hXa.
  exact: IH hD a b x ha hb hXa hXb.
pose original : set S := [set i | i \in s].
pose U := ~` (\bigcup_(i in original) C i).
pose cube (i : IC) := giusti_calderon_zygmund_cube corner side i.1 i.2.
have [B [hCount [hU [hDisj hCover]]]] :
    exists B : set IC, countable B /\ (forall i, B i -> cube i `<=` U /\ exists x, cube i x) /\
      (forall i j x, B i -> B j -> cube i x -> cube j x -> i = j) /\
      root `&` U `<=` \bigcup_(i in B) cube i.
  have [h1 [h2 [h3 h4]]] := @giusti_2_3_open_dyadic_partition R n corner side hSide U
    (@giusti_jn_cube_residual_open R n root s).
  eexists; split; first exact: h1.
  split; first exact: h2.
  by split.
pose r : S := exist _ (corner, side) (conj hSide (fun _ hx => hx)).
have hChild i : exists t : S, B i -> Q t = cube i.
  case: (pselect (B i))=> hi; last by exists r.
  have [t he] := @giusti_jn_dyadic_child_cube R n root r i.1 i.2 (hU i hi).2.
  by exists t.
have [child hEq] := choice hChild.
pose D := original `|` child @` B.
exists D; split.
- rewrite /D -bigcup2E; apply: bigcup_countable; first exact: countableP.
  move=> [|[|k]] _ /=.
  + exact: finite_set_countable (finite_seq s).
  + exact: (sub_countable (card_image_le child B) hCount).
  exact: countable0.
split; first by move=> i hi; left.
split; first by move=> i _; exact: (@giusti_jn_cube_within R n root i).
split.
- move=> a b x [ha|[i hi <-]] [hb|[j hj <-]] hXa hXb.
  + exact: (hOriginal s hPair a b x ha hb hXa hXb).
  + have hInU := (hU j hj).1 x ltac:(by rewrite -(hEq j hj)).
    exfalso; apply: hInU; exists a=> //.
    exact: (@giusti_jn_cube_closed_enlargement R n root a x hXa).
  + have hInU := (hU i hi).1 x ltac:(by rewrite -(hEq i hi)).
    exfalso; apply: hInU; exists b=> //.
    exact: (@giusti_jn_cube_closed_enlargement R n root b x hXb).
  have e := @hDisj i j x hi hj ltac:(by rewrite -(hEq i hi)) ltac:(by rewrite -(hEq j hj)).
  by rewrite e.
pose faces a := C a `\` Q a.
have hNull := @measure_null_countable_union R E [the choiceType of S] Leb hLeb original faces
  (finite_set_countable (finite_seq s)) (fun a _ => @giusti_jn_closed_cube_null_faces R n root a).
rewrite /measure_almost_everywhere.
apply: (@measure_null_subset R E Leb hLeb _ _ _ hNull)=> x hNo.
case: (pselect ((\bigcup_(a in original) Q a) x))=> [[a ha hXa]|hNot].
- exfalso; apply: hNo=> _; exists a=> //; by left.
case: (pselect (U x))=> [hIn|hOut].
- exfalso; apply: hNo=> hRoot.
  have [i hi hXi] := hCover x (conj hRoot hIn).
  exists (child i); first by right; exists i.
  by rewrite (hEq i hi).
have [a ha hXa] : (\bigcup_(i in original) C i) x.
  by case: (pselect ((\bigcup_(i in original) C i) x)).
exists a=> //; split=> // hX.
apply: hNot; by exists a.
Qed.
End CoveringPartition.
