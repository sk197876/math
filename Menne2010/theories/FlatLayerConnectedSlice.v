(** Menne (2010), proof of 3.1, p. 379.
    A slice of an open Euclidean ball by an affine plane
    is connected. Local density values on the same slice
    therefore agree throughout the slice. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormMetric Hom HilbertFormCompactness InnerConvex NormLinearDomainLaws NormConvexConnected
  EuclideanDistributionMeasureContext IsotropyGroupTopology ConnectedSetType ConnectedLocalConstancy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConnectedSlice.
Variables (R : realType) (n l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation N n := (inner_norm (P n)).
Local Notation hN n := (inner_norm_real_norm (P n)).
Local Notation X := (inner_metric_space (P n)).
Local Notation F := (real_norm_metric_space (hN n)).
Variable q : Hom (E n) (E l).
Variables (a : X) (r : R) (y : E l).
Local Notation U := [set x : X | mdist a x < r].
Local Notation slice := [set x : X | U x /\ q x = y].

Lemma menne_flat_layer_ball_slice_connected : connected slice.
Proof.
have convex : @is_inner_convex R (E n) slice.
  move=> x z [hx qx] [hz qz] t t0 t1; split.
  - have h := @norm_open_ball_convex R (E n) (N n) (hN n) a r.
    have same w : mdist a w = N n (w-a).
      by rewrite inner_metric_distanceE -[w-a]opprB inner_normN.
    change (mdist a ((1-t) *: x+t *: z) < r).
    rewrite same.
    change (is_true (mdist a x < r)) in hx.
    change (is_true (mdist a z < r)) in hz.
    rewrite (same x) in hx.
    rewrite (same z) in hz.
    exact (@h x z hx hz t t0 t1).
  - change (q ((1-t) *: x+t *: z) = y).
    rewrite linearD !linearZ.
    change ((1-t) *: q x+t *: q z = y).
    by rewrite qx qz -scalerDl subrK scale1r.
have connected_F := @norm_inner_convex_connected R (E n) (N n) (hN n) slice convex.
have h := @connected_continuous_connected F X slice (fun x : F => (x : X))
  connected_F (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)).
by rewrite image_id in h.
Qed.

Theorem menne_flat_layer_constancy_along_slice (Y : Type) (v : X -> Y) :
  (forall z, slice z -> exists W : set X, open W /\ W z /\
    forall w, W w -> slice w -> v w = v z) ->
  forall x z, slice x -> slice z -> v z = v x.
Proof.
move=> local x z hx hz.
pose S := [the topologicalType of set_type slice].
pose f (w : S) := v (set_val w).
have connected_S : @connected S setT :=
  @connected_set_type X slice menne_flat_layer_ball_slice_connected.
have local_S (w : S) : nbhs w [set u : S | setT u /\ f u = f w].
  have [W [open_W [in_W same]]] := local (set_val w) (set_valP w).
  have open_W' : open ((@set_val X slice) @^-1` W).
    exact: (continuousP (@set_val X slice)).1 (@set_type_val_continuous X slice) W open_W.
  apply: (filterS _ (open_nbhs_nbhs (conj open_W' in_W)))=> u in_Wu.
  by split; last exact: same (set_val u) in_Wu (set_valP u).
pose X0 := @exist X (fun w => w \in slice) x (mem_set hx).
pose Z0 := @exist X (fun w => w \in slice) z (mem_set hz).
exact: (@connected_local_constancy S Y setT f connected_S (fun w _ => local_S w) X0 Z0 Logic.I Logic.I).
Qed.

End ConnectedSlice.
