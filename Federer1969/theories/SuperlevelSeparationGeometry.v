(** Federer (1969), 4.1.29, p. 387: the separation proof
    chooses D={x:psi(x)>=r}. Continuity makes D closed,
    C belongs to its interior when psi=1 on C and r<1,
    and D lies in W when psi vanishes off W and r>0.
    The neighbourhood D union V is open because V contains
    the entire level psi=r. These are topological consequences
    independent of the later choice of the regular value. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From mathcomp.analysis.normedtype_theory Require Import num_normedtype.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [retraction_strict_superlevel_open]: the open
    strict superlevel inside D in 4.1.29, p. 387. *)
Lemma retraction_strict_superlevel_open (R : realType)
    (X : topologicalType) (psi : X -> R^o) (r : R) :
  continuous psi -> open [set x | r < psi x].
Proof.
move=> hPsi.
change (open (psi @^-1` [set t : R^o | r<t])).
apply: (continuousP psi).1 hPsi _ _.
exact: open_gt.
Qed.

(** Source for [retraction_superlevel_closed]: the assertion
    that D is closed in 4.1.29, p. 387. *)
Lemma retraction_superlevel_closed (R : realType)
    (X : topologicalType) (psi : X -> R^o) (r : R) :
  continuous psi -> closed [set x | r <= psi x].
Proof.
move=> hPsi.
change (closed (psi @^-1` [set t : R^o | r<=t])).
apply: preimage_closed; last exact: closed_ge.
by move=> x _; exact: (@hPsi x).
Qed.

(** Source for [retraction_superlevel_neighbourhood_open]:
    D union V is open in 4.1.29, p. 387. The level itself
    belongs to V; no compactness or boundedness is required. *)
Lemma retraction_superlevel_neighbourhood_open (R : realType)
    (X : topologicalType) (psi : X -> R^o) (r : R) (V : set X) :
  continuous psi -> open V ->
  (forall x, psi x=r -> V x) ->
  open ([set x | r<=psi x] `|` V).
Proof.
move=> hPsi hV hLevel.
have hSets : [set x | r<=psi x] `|` V =
    [set x | r<psi x] `|` V.
  apply/seteqP; split=> x.
  - move=> [hGe|hVx]; last by right.
    change (is_true (r <= psi x)) in hGe.
    move: hGe; rewrite le_eqVlt=> /orP [/eqP hEq|hLt].
    + right; exact: (@hLevel x (esym hEq)).
    + by left.
  - move=> [hGt|hVx]; last by right.
    left; change (is_true (r <= psi x)).
    change (is_true (r < psi x)) in hGt; exact: ltW hGt.
rewrite hSets; apply: openU; last exact: hV.
exact: (@retraction_strict_superlevel_open R X psi r hPsi).
Qed.

(** Source for [retraction_superlevel_contains_interior]:
    C is contained in Int D in 4.1.29, p. 387. *)
Lemma retraction_superlevel_contains_interior (R : realType)
    (X : topologicalType) (psi : X -> R^o) (r : R) (C : set X) :
  continuous psi -> r<1 ->
  (forall x, C x -> psi x= 1) ->
  C `<=` interior [set x | r<=psi x].
Proof.
move=> hPsi hr hOne x hx.
pose O : set X := [set y | r<psi y].
have hOpen : open O := @retraction_strict_superlevel_open R X psi r hPsi.
have hIn : O x by change (is_true (r < psi x)); rewrite (@hOne x hx).
have hInInterior : interior O x.
  by rewrite ((interior_id O).1 hOpen).
have hOD : O `<=` [set y | r<=psi y].
  move=> y hy; change (is_true (r < psi y)) in hy.
  change (is_true (r <= psi y)); exact: ltW hy.
exact: (@interiorS X O [set y | r<=psi y] hOD x hInInterior).
Qed.

(** Source for [retraction_superlevel_inside]: D is contained
    in the prescribed W in 4.1.29, p. 387. The positive level
    avoids the zero values outside W. *)
Lemma retraction_superlevel_inside (R : realType)
    (X : Type) (psi : X -> R) (r : R) (W : set X) :
  0<r -> (forall x, ~W x -> psi x=0) ->
  [set x | r<=psi x] `<=` W.
Proof.
move=> hr hZero x hx.
case: (pselect (W x))=> // hNot.
have hLe : r<=0 by rewrite -(@hZero x hNot); exact: hx.
have hFalse := lt_le_trans hr hLe.
by rewrite ltxx in hFalse.
Qed.
