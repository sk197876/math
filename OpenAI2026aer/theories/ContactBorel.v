(** OpenAI (2026), Lemma 4.1. Reduction to a fundamental
    cell is Borel measurable. The source measure can therefore
    be tested on the compact set of representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp cardinality functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates.
From Federer Require Import TopologicalBorel BorelFamilyBasic
  BorelFunctionUP BorelFunctionBasic.
From OpenAI2026aer Require Import ContactCell.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Choice.
Variables (X : topologicalType) (J : countType) (A : J -> set X).

(** Source for [aer_contact_borel_choice]: blueprint ct:new-conventions.
    A countable Borel cover is made disjoint by choosing the
    first admissible index in an enumeration. *)
Lemma aer_contact_borel_choice :
    (forall i, borel_set (A i)) -> (forall x, exists i, A i x) ->
    exists z : X -> J, (forall x, A (z x) x) /\
      forall i, borel_set [set x | z x = i].
Proof.
move=> ba cover.
have least x : exists i, A i x /\ forall j, A j x -> (pickle i <= pickle j)%N.
  pose P n := `[<exists i, A i x /\ pickle i = n>].
  have ex : exists n, P n.
    have [i hi] := cover x; exists (pickle i).
    by apply/asboolP; exists i.
  have [n /asboolP[i [hi eq]] mn] := @ex_minnP P ex.
  exists i; split; first exact hi.
  by move=> j hj; rewrite eq; apply: mn; apply/asboolP; exists j.
have [z hz] := choice least.
exists z; split; first by move=> x; exact (hz x).1.
move=> i.
pose earlier := [set j : J | (pickle j < pickle i)%N].
have eq : [set x | z x = i] = A i `\` (\bigcup_(j in earlier) A j).
  apply/seteqP; split=> x.
  - move=> zi; split; first by rewrite -zi; exact (hz x).1.
    move=> [j hj h]; move: hj.
    by rewrite /earlier /= -zi ltnNge ((hz x).2 j h).
  - move=> [hi no].
    apply: (pcan_inj pickleK); apply/eqP; rewrite eqn_leq ((hz x).2 i hi) /=.
    rewrite leqNgt; apply/negP=> smaller; apply: no.
    by exists (z x); [exact smaller | exact (hz x).1].
rewrite eq; apply: borel_set_difference; first exact: ba.
apply: borel_set_countable_union; first exact: countableP.
by move=> j _; exact: ba.
Qed.
End Choice.

Section Representatives.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation lattice := {ffun 'I_n -> int}.
Variable l : R.
Local Notation cube := (@aer_contact_cube R n l).
Local Notation cell := (@aer_contact_cell R n l).
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation Z := (@metric_subset R [the metricType R of X] cube).

(** Source for [aer_contact_cell_borel]: blueprint ct:new-conventions.
    Write the cell as the intersection of the coordinate
    conditions. The complement is a finite union. *)
Lemma aer_contact_cell_borel : borel_set cell.
Proof.
pose A i := [set x : X | 0 <= x i < l].
have ge i (a : R) : closed [set x : X | a <= x i].
  apply: (@preimage_closed X line (fun x => x i) [set t | a <= t]).
  - by move=> x _; exact (@euclidean_coordinate_continuous R n i x).
  - exact: closed_ge.
have ba i : borel_set (A i).
  have eq : A i = [set x : X | 0 <= x i] `\` [set x : X | l <= x i].
    apply/seteqP; split=> x.
    + move=> /andP[xp xl]; split; first exact xp.
      by move=> h; rewrite ltNge h in xl.
    + by move=> [xp xl]; rewrite /A /= xp ltNge; apply/negP.
  rewrite eq; apply: borel_set_difference; apply: closed_borel_set; exact: ge.
have eq : cell = ~` (\bigcup_i (~` A i)).
  apply/seteqP; split=> x.
  - by move=> hx [i _ hi]; exact (hi (hx i)).
  - move=> hx i; apply: contrapT=> bad; apply: hx; by exists i.
rewrite eq; apply: borel_set_complement.
apply: borel_set_countable_union; first exact: countableP.
by move=> i _; exact: borel_set_complement (ba i).
Qed.

Hypothesis lp : 0 < l.
Local Notation rep := (@aer_contact_rep R n l lp).

(** Source for [aer_contact_rep_borel]: blueprint eq:ct:conv:partition.
    On each half-open translate the inverse image of a
    relatively open set is a translate of a Borel set. *)
Theorem aer_contact_rep_borel : is_borel_function rep.
Proof.
move=> U [O hO <-].
pose tr (z : lattice) (x : X) := (x-v z : X).
have ct z : continuous (tr z).
  move=> x; exact (@continuousB R X X id (fun _ => v z) x
    (@cvg_id _ (nbhs x)) (@cst_continuous X X (v z) x)).
have seteq : rep @^-1` ((fun y : Z => (val y : X)) @^-1` O) =
    \bigcup_(z : lattice) (tr z @^-1` (cell `&` O)).
  apply/seteqP; split=> x.
  - move=> hx; exists (@aer_contact_index R n l x); first exact I.
    split; first exact (@aer_contact_reduction R n l lp x).
    change (O (val (rep x))) in hx.
    by rewrite (@aer_contact_rep_val R n l lp x) in hx.
  - move=> [z _ [hz ho]].
    change (O (val (rep x))).
    by rewrite (@aer_contact_rep_val R n l lp x) /aer_contact_reduce
      ((@aer_contact_cell_index R n l lp x z).1 hz).
rewrite seteq; apply: borel_set_countable_union; first exact: countableP.
move=> z _.
apply: (@borel_function_preimage X X (tr z) (continuous_borel_function (ct z))).
exact (@borel_family_binary_intersection X setT _ (borel_sets_family X)
  cell O aer_contact_cell_borel (open_borel_set hO)).
Qed.
End Representatives.

Section Cover.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation lattice := {ffun 'I_n -> int}.
Variables (l : R) (E : set X).
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation Z := (@metric_subset R [the metricType R of X] E).

(** Source for [aer_contact_cover]: blueprint ct:contact.
    The translates of E cover the ambient space. *)
Definition aer_contact_cover := forall x : X, exists z, E (x-v z).

(** Source for [aer_contact_cover_cube]: blueprint ct:new-conventions.
    In particular one may take the closed fundamental cube. *)
Lemma aer_contact_cover_cube : 0 < l -> forall x : X, exists z,
    @aer_contact_cube R n l (x-v z).
Proof.
move=> lp x; exists (@aer_contact_index R n l x).
exact (@aer_contact_cell_sub R n l _ (@aer_contact_reduction R n l lp x)).
Qed.

(** Source for [aer_contact_borel_cover]: blueprint ct:contact.
    An arbitrary compact set of representatives may contain
    several points in one class. The choice can be made Borel
    measurable in the relative topology of E. *)
Theorem aer_contact_borel_cover :
    compact E -> aer_contact_cover ->
    exists p : X -> Z, is_borel_function p /\
      forall x, exists z, val (p x) = x-v z.
Proof.
move=> ce cover.
pose tr (i : lattice) (x : X) := (x-v i : X).
have ct i : continuous (tr i).
  move=> x; exact (@continuousB R X X id (fun _ => v i) x
    (@cvg_id _ (nbhs x)) (@cst_continuous X X (v i) x)).
pose A i := tr i @^-1` E.
have ba i : borel_set (A i).
  apply: (@borel_function_preimage X X _ (@continuous_borel_function X X _ (ct i))).
  exact (closed_borel_set (compact_closed (@metric_hausdorff R X) ce)).
have [z [member fibre]] := @aer_contact_borel_choice X
  [the countType of lattice] A ba cover.
pose p x : Z := Sub (tr (z x) x) (mem_set (member x)).
have valp x : val (p x) = tr (z x) x by rewrite /p SubK.
exists p; split; last by move=> x; exists (z x); exact (valp x).
move=> U [O hO <-].
have eq : p @^-1` ((fun y : Z => (val y : X)) @^-1` O) =
    \bigcup_(i : lattice) ([set x | z x = i] `&` (tr i @^-1` O)).
  apply/seteqP; split=> x.
  - move=> hx; change (O (val (p x))) in hx; rewrite valp in hx.
    by exists (z x); [exact I | split].
  - move=> [i _ [zi ho]].
    by change (O (val (p x))); rewrite valp zi.
rewrite eq; apply: borel_set_countable_union; first exact: countableP.
move=> i _; apply: (borel_family_binary_intersection
  (borel_sets_family X) (fibre i)).
exact (@continuous_borel_function X X _ (ct i) O hO).
Qed.
End Cover.
