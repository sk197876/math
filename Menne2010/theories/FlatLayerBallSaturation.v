(** Menne (2010), proof of 3.1, p. 379.
    Local product descriptions agree on each connected ball
    slice. Its multiplicity is constant and if the slice has
    positive density anywhere, every point of it is in support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricDensities PartialFunctionUP MeasureSupport.
From Menne2010 Require Import FlatLayerConnectedSlice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerBallSaturation.
Variables (R : realType) (k n l : nat).
Local Notation E n := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Variable Q : Hom (E n) (E l).
Variables (a : X) (r : R) (mu : set X -> \bar R).
Local Notation U := [set x : X | mdist a x < r].
Local Notation S := (measure_support mu).
Local Notation density := (metric_density k mu).

Theorem menne_flat_layer_ball_saturation :
  (forall z, U z -> exists c : \bar R,
    partial_function_graph density z c /\ (S z <-> (0 < c)%E)) ->
  (forall z, U z -> exists W : set X, exists c : \bar R,
    [ /\ open W, W z &
      forall x, U x -> W x -> Q x = Q z -> partial_function_graph density x c ]) ->
  forall x z, U x -> U z -> Q x = Q z ->
    (forall c, partial_function_graph density x c <-> partial_function_graph density z c) /\
    (S x <-> S z).
Proof.
move=> exists_density locally_constant_density.
have choose_value (x : X) : exists c : \bar R, U x -> partial_function_graph density x c /\
    (S x <-> (0 < c)%E).
  case: (pselect (U x))=> hx.
  - have [c hc] := exists_density x hx; by exists c.
  - by exists 0%E=> bad; case: (hx bad).
have [v value_v] := choice choose_value.
move=> x z hx hz same_layer.
have constancy : v z = v x.
  apply: (@menne_flat_layer_constancy_along_slice R n l Q a r (Q x) (\bar R) v).
  - move=> y [hyU hyQ].
    have [W [c [open_W Wy matches]]] := locally_constant_density y hyU.
    exists W; split; first exact: open_W.
    split; first exact: Wy.
    move=> w Ww [hwU hwQ].
    have y_c := matches y hyU Wy erefl.
    have w_c := matches w hwU Ww (eq_trans hwQ (esym hyQ)).
    exact: eq_trans (partial_function_single_valued (value_v w hwU).1 w_c)
      (esym (partial_function_single_valued (value_v y hyU).1 y_c)).
  - by split.
  - by split; last exact: esym same_layer.
split.
- move=> c; split=> h.
  + have equal := partial_function_single_valued h (value_v x hx).1.
    by rewrite equal -constancy; exact: (value_v z hz).1.
  + have equal := partial_function_single_valued h (value_v z hz).1.
    by rewrite equal constancy; exact: (value_v x hx).1.
- by rewrite (value_v x hx).2 (value_v z hz).2 constancy.
Qed.

End FlatLayerBallSaturation.
