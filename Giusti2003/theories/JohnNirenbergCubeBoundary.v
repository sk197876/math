(** Giusti (2003), Lemma 2.3, (2.28), p. 58.
    Enlarging a half-open cube to include its upper faces adds a
    null set. The complement of finitely many closed cubes is open. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanCoordinateHalfspaces EuclideanCoordinateHyperplaneNull
  MeasureUP MeasureAlmostUP MeasureAlmostBasic.
From Giusti2003 Require Import JohnNirenbergCubes.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Boundary.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := (giusti_jn_cube root).
Local Notation Q := (@giusti_jn_cube_domain R n root).

Definition giusti_jn_closed_cube (s : S) : set E :=
  [set x | forall j, (proj1_sig s).1 j <= x j <= (proj1_sig s).1 j + (proj1_sig s).2].
Local Notation C := giusti_jn_closed_cube.

Lemma giusti_jn_cube_nonempty (s : S) : exists x, Q s x.
Proof.
exists (proj1_sig s).1=> j.
by rewrite lexx /= ltrDl (proj2_sig s).1.
Qed.

Lemma giusti_jn_cube_closed_enlargement (s : S) : Q s `<=` C s.
Proof. move=> x hx j; have /andP [hL hU] := hx j; by rewrite hL (ltW hU). Qed.

Lemma giusti_jn_closed_cube_closed (s : S) : closed (C s).
Proof.
pose c := (proj1_sig s).1.
pose w := (proj1_sig s).2.
have e : C s = \bigcap_(j : 'I_n) [set x : E | (c j <= x j) && (x j <= c j + w)].
  apply/seteqP; split=> x hx; first by move=> j _; exact: hx j.
  by move=> j; exact: hx j I.
rewrite e; apply: closed_bigI=> j _.
have e' : [set x : E | (c j <= x j) && (x j <= c j + w)] =
    (~` [set x : E | x j < c j]) `&` (~` [set x : E | c j + w < x j]).
  apply/seteqP; split=> x.
  - move/andP=> [hL hR]; split; apply/negP.
    + by rewrite -leNgt.
    by rewrite -leNgt.
  move=> [hL hR]; apply/andP; split; rewrite leNgt; exact/negP.
rewrite e'; apply: closedI; apply: open_closedC.
- exact: euclidean_coordinate_lower_halfspace_open.
exact: euclidean_coordinate_upper_halfspace_open.
Qed.

Lemma giusti_jn_closed_cube_null_faces (s : S) : Leb (C s `\` Q s) = 0%E.
Proof.
pose c := (proj1_sig s).1.
pose w := (proj1_sig s).2.
pose faces j := [set x : E | x j = c j + w].
apply: (@measure_null_subset R E Leb hLeb _ (\bigcup_(j : 'I_n) faces j)).
- move=> x [hC hNot].
  case: (pselect ((\bigcup_(j : 'I_n) faces j) x))=> // hNoFace.
  exfalso; apply: hNot=> j.
  have /andP [hL hU] := hC j.
  rewrite hL /= lt_neqAle hU andbT.
  apply/eqP=> he; apply: hNoFace.
  by exists j.
apply: (@measure_null_countable_union R E [the choiceType of 'I_n] Leb hLeb setT faces).
- exact: countableP.
by move=> j _; exact: euclidean_coordinate_hyperplane_null.
Qed.

Lemma giusti_jn_cube_residual_open (s : seq S) :
  open (~` (\bigcup_(a in [set i | i \in s]) C a)).
Proof.
elim: s=> [|a s IH].
- have -> : (\bigcup_(a in [set i | i \in [::]]) C a) = set0.
    by apply/seteqP; split=> // x [i]; rewrite /= in_nil.
  by rewrite setC0; exact: openT.
have -> : (\bigcup_(i in [set j | j \in a::s]) C i) =
    C a `|` \bigcup_(i in [set j | j \in s]) C i.
  apply/seteqP; split=> x.
  - move=> [i]; rewrite /= in_cons=> /orP [/eqP ->|hi] hx.
    + by left.
    right; by exists i.
  move=> [ha|[i hi hx]].
  - exists a=> //; by rewrite /= in_cons eqxx.
  exists i=> //; by rewrite /= in_cons hi orbT.
rewrite setCU.
exact (openI (closed_openC (@giusti_jn_closed_cube_closed a)) IH).
Qed.
End Boundary.
