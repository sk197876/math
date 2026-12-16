(** OpenAI (2026), proof of Proposition 4.3.
    Divide a signed weight into weights on the small cells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls.
From OpenAI2026aer Require Import InwardSignedWeight InwardProduct InwardCover
  InwardTent SeparationCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallPartition.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation K := ((4*(1+1):R)^+m).
Local Notation A := (4+8*K).

(** Source for [aer_contact_small_coefficient]: blueprint
    eq:ct:group-budget-sum. Use the same normalisation
    on each member of the cover. *)
Definition aer_contact_small_coefficient := @aer_inward_product_scale R 1 A 1.
Local Notation C := aer_contact_small_coefficient.

(** Source for [aer_contact_small_coefficient_positive]: blueprint
    eq:ct:group-budget-sum. *)
Lemma aer_contact_small_coefficient_positive : 0 < C.
Proof.
have kn := exprn_ge0 m (mulr_ge0 (ler0n R 4) (addr_ge0 ler01 ler01)).
by rewrite /C /aer_inward_product_scale mul1r; lra.
Qed.

Variable x : X.
Variable r : R.
Let h := r/64.

(** Source for [aer_contact_small_partition]: blueprint
    eq:ct:group-budget and eq:ct:group-budget-sum. For this
    fixed ratio of radii even the number of cells is bounded
    in terms of the dimension. The extra margin in the support
    of the pieces permits a change of linear coordinates. *)
Theorem aer_contact_small_partition (w : X -> R) :
    0 < r -> (forall y, 0 <= w y <= 1) ->
    (forall y z, `|w y-w z|*r <= mdist y z) ->
    (forall y, r < mdist x y -> w y = 0) ->
    exists (k : nat) (z : 'I_k -> X) (v : 'I_k -> X -> R),
      [ /\ (k%:R:R) <= (8*64)^+m, (forall i, mdist x (z i) <= r),
        (forall i, aer_inward_signed_weight (z i) h (v i)),
        (forall i y, 3*h/4 <= mdist (z i) y -> v i y = 0) &
        forall y, w y = C*(\sum_i v i y) ].
Proof.
move=> rp span lip off.
have hp : 0 < h by rewrite /h; lra.
have hr : h <= r by rewrite /h; lra.
have small : 1*h*(1+1) <= r by rewrite /h; lra.
have [k [z [centres cover total count]]] :=
  @aer_contact_cell_centres R m x r 1 h 1 rp hp (lexx _) (lexx _) small.
rewrite !mul1r in centres cover total.
pose theta := @aer_inward_piece R V h k z.
pose H := fun i y => @aer_inward_hit R m (1*h) (z i) y.
have hn i y : 0 <= H i y by rewrite /H /aer_inward_hit; case: ifP=> _; lra.
have active i y : aer_inward_tent h (z i) y <> 0 -> 1 <= H i y.
  move=> nz; rewrite /H /aer_inward_hit mul1r.
  case: (leP (mdist (z i) y) h)=> // far.
  by exfalso; apply: nz; apply: aer_inward_tent_off; lra.
have ap : 0 <= A := addr_ge0 (ler0n R 4)
  (mulr_ge0 (ler0n R 8) (exprn_ge0 m (mulr_ge0 (ler0n R 4)
    (addr_ge0 ler01 ler01)))).
pose v i := @aer_inward_product_test R V 1 A 1 (theta i) w.
exists k,z,v; split.
- rewrite -(ler_pM2r (exprn_gt0 m hp)).
  have eqn : 64*h = r by rewrite /h; field.
  rewrite -[((8*64):R)^+m*h^+m]exprMn -[(8:R)*64*h]mulrA eqn [(8*r)^+m]exprMn.
  exact total.
- exact centres.
- move=> i; apply: (@aer_inward_product_signed R V (z i) h 1 A 1 (theta i)
    w hp ltr01 ap ler01 (@aer_inward_piece_bounds R V h hp k z i) _
    (@aer_inward_piece_difference R V h hp k z K H count hn active i)
    (fun y _ => span y)).
  + by move=> y far; apply: aer_inward_piece_off; lra.
  move=> y u _ _; rewrite !mul1r.
  exact (le_trans (ler_wpM2l (normr_ge0 _) hr) (lip y u)).
- move=> i y far; by rewrite /v /aer_inward_product_test /theta
    (aer_inward_piece_off far) !mul0r.
move=> y; rewrite mulr_sumr.
under eq_bigr do rewrite (@aer_inward_product_recover R V 1 A 1 (theta _) w
  ltr01 ap ler01 y).
rewrite -mulr_suml.
case: (leP (mdist x y) r)=> near.
- by rewrite /theta (@aer_inward_piece_sum R V h hp k z y (cover y near)) mul1r.
by rewrite (off y near) mulr0.
Qed.
End SmallPartition.
