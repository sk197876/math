(** Giusti (2003), Theorem 10.3. Disjointify the finite
    measurable cover used to assemble one derivative field
    from its local representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureCountableClosure
  SetSequenceDisjointification.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section BoundaryFiniteCoverCells.
Variables (R : realType) (X : choiceType) (N : nat).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable U : set X.
Variable P : 'I_N.+1 -> set X.
Hypotheses (hP : forall j, P j `<=` U)
  (hM : forall j, measure_measurable mu (P j)) (hCover : U `<=` \bigcup_j P j).

Theorem giusti_10_3_finite_cover_cells :
  exists C : 'I_N.+1 -> set X,
    (forall i, C i `<=` P i) /\ (forall i, measure_measurable mu (C i)) /\
    (forall i j, i != j -> forall x, C i x -> ~ C j x) /\
    U = \bigcup_i C i.
Proof.
pose E j := nth set0 [seq P i | i <- enum 'I_N.+1] j.
have eE (j : 'I_N.+1) : E j = P j.
  by rewrite /E (nth_map ord0) ?size_enum_ord ?ltn_ord // nth_ord_enum.
have eOut j : (N.+1 <= j)%N -> E j = set0.
  by move=> hj; rewrite /E nth_default // size_map size_enum_ord.
pose C (j : 'I_N.+1) := set_sequence_disjointify E j.
have hEM j : measure_measurable mu (E j).
  case: (ltnP j N.+1)=> hj.
  - have hEq : E j = P (Ordinal hj) := eE (Ordinal hj).
    by rewrite hEq; exact: hM.
  by rewrite (eOut j hj); exact: measure_measurable_empty hm.
exists C; split.
- move=> j x hx.
  have h := hx.1.
  by rewrite eE in h.
split.
- move=> j.
  apply: (@measure_measurable_difference R X mu hm); first exact: hEM.
  apply: (@measure_measurable_countable_union R X nat mu hm _ _); first exact: countableP.
  by move=> i _; exact: hEM i.
split.
- move=> i j hij.
  have hne : (i : nat) != (j : nat).
    apply/negP=> /eqP he; move/negP: hij; apply.
    by apply/eqP; exact: val_inj he.
  exact: (@set_sequence_disjointify_disjoint X E i j hne).
apply/seteqP; split=> x.
- move=> hx.
  have hE : (\bigcup_j E j) x.
    have [j _ hj] := @hCover x hx.
    by exists (j : nat)=> //; rewrite eE.
  rewrite -set_sequence_disjointify_union in hE.
  have [j _ hj] := hE.
  case: (ltnP j N.+1)=> hJ.
  + by exists (Ordinal hJ).
  have h0 := hj.1.
  by rewrite (eOut j hJ) in h0.
move=> [j _ hj].
apply: (@hP j x).
have h := hj.1.
by rewrite eE in h.
Qed.
End BoundaryFiniteCoverCells.
