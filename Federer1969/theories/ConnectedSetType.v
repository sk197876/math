(** Federer (1969), 4.1.31, p. 389:
    connectedness of the submanifold B
    is connectedness of its actual point
    type with the relative topology. This
    general topology adapter uses the
    existing initial-topology specification. *)
From mathcomp Require Import all_boot boolp functions classical_sets topology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [connected_set_type]: the
    relative-topology interpretation of connected B
    in 4.1.31, p. 389. Arbitrary
    subsets, including the empty set,
    retain exactly their ambient relative
    connectedness; no openness or closedness
    of B is required. *)
Theorem connected_set_type (X : topologicalType) (A : set X) :
  connected A ->
  @connected [the topologicalType of set_type A] setT.
Proof.
move=> hConnected C hNonempty [O hO hCO] [F hF hCF].
have hOpen : open C by rewrite hCO; exact: openI openT hO.
have hClosed : closed C by rewrite hCF; exact: closedI closedT hF.
have [V hV hVC] : exists2 V : set X, open V & set_val @^-1` V = C.
  exact hOpen.
have [W hW hWC] : exists2 W : set X, open W & set_val @^-1` W = ~` C.
  exact: closed_openC hClosed.
pose D : set X := set_val @` C.
have hDNonempty : D !=set0.
  have [b hB] := hNonempty; exists (set_val b); by exists b.
have hDOpen : D = A `&` V.
  apply/seteqP; split=> x.
  - move=> [b hB <-]; split; first exact: set_valP.
    change ((set_val @^-1` V) b); by rewrite hVC.
  - move=> [hA hVX].
    exists (exist _ x (mem_set hA)); last by [].
    by rewrite -hVC /=.
have hDClosed : D = A `&` ~` W.
  apply/seteqP; split=> x.
  - move=> [b hB <-]; split; first exact: set_valP.
    move=> hWB; have hNot : (~` C) b.
      by rewrite -hWC.
    exact: hNot hB.
  - move=> [hA hNotW].
    pose b : set_type A := exist _ x (mem_set hA).
    have hB : C b.
      apply: contrapT => hNotB; apply: hNotW.
      have hWB : (set_val @^-1` W) b by rewrite hWC.
      exact hWB.
    by exists b.
have hWhole : D = A.
  apply: (hConnected D hDNonempty).
  - by exists V.
  - exists (~` W); first exact: open_closedC hW.
    exact hDClosed.
apply/seteqP; split; first by move=> b hB.
move=> b _.
have hDb : D (set_val b) by rewrite hWhole; exact: set_valP.
have [c hC hValue] := hDb.
have hEqual : c = b := val_inj hValue.
by rewrite -hEqual.
Qed.
