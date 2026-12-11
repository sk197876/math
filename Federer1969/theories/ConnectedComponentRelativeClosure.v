(** General topology used for components in
    Federer (1969), 4.1.31(2), p. 390:
    a component is closed relative to
    the original submanifold, even when the
    submanifold is not ambiently closed. *)
From mathcomp Require Import all_boot boolp functions classical_sets topology.
From Federer Require Import ConnectedIntermediateClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [connected_component_relative_closure]: the
    original component C in the patching
    of 4.1.31(2), p. 390,
    contains every point of B in
    its closure. The proof uses only
    connectedness and component maximality. *)
Theorem connected_component_relative_closure (X : topologicalType)
    (B : set X) a :
  B a -> B `&` closure (connected_component B a) `<=` connected_component B a.
Proof.
move=> hBa.
pose C := connected_component B a.
pose D := B `&` closure C.
have hCD : C `<=` D.
  move=> x hX; split; first exact: (@connected_component_sub X B a x hX).
  exact: subset_closure hX.
have hConnected : connected D.
  apply: (connected_intermediate_closure (@component_connected X B a) hCD).
  by move=> x [_ h].
have hA : D a := hCD a (connected_component_refl hBa).
exact: (@connected_component_max X B D a hA (fun x hx => hx.1) hConnected).
Qed.
