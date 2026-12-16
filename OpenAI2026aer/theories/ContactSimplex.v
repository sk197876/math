(** OpenAI (2026), Lemma 4.1. Elementary properties of the
    simplex of probabilities on a nonempty finite set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerConvex FiniteCoordinates
  EuclideanCoordinateLoneBound EuclideanCoordinateTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Simplex.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation e := (@coordinate_basis R n).

(** Source for [aer_contact_simplex]: blueprint ct:new-finite.
    The coordinates are nonnegative and have sum one. *)
Definition aer_contact_simplex : set X :=
  [set x | (forall i, 0 <= x i) /\ \sum_i x i = 1].

(** Source for [aer_contact_vertex]: blueprint br:cor:simplex.
    The coordinate vectors belong to the simplex. *)
Lemma aer_contact_vertex i : aer_contact_simplex (e i).
Proof.
split.
- move=> j; by rewrite /coordinate_basis ffunE; case: ifP.
- under eq_bigr do rewrite /coordinate_basis ffunE.
  by rewrite -big_mkcond big_pred1_eq.
Qed.

(** Source for [aer_contact_simplex_closed]: blueprint br:cor:simplex.
    The simplex is closed in its ambient Euclidean space. *)
Lemma aer_contact_simplex_closed : closed aer_contact_simplex.
Proof.
have eq : aer_contact_simplex =
    (\bigcap_i [set x : X | 0 <= x i]) `&` [set x : X | \sum_i x i = 1].
  apply/seteqP; split=> x [hx h]; split=> //.
  - by move=> i _; exact: hx.
  - by move=> i; exact: hx i I.
rewrite eq; apply: closedI.
- apply: closed_bigI=> i _.
  have -> : [set x : X | 0 <= x i] =
      (fun x : X => (x i : R^o)) @^-1` [set t : R^o | 0 <= t] by [].
  apply: preimage_closed; last exact: closed_ge.
  by move=> x _; exact: euclidean_coordinate_continuous.
- have c : continuous (fun x : X => (\sum_i x i : R^o)).
    apply: continuous_big; first exact: add_continuous.
    move=> i _; exact: euclidean_coordinate_continuous.
  have -> : [set x : X | \sum_i x i = 1] =
      (fun x : X => (\sum_i x i : R^o)) @^-1` [set (1 : R^o)].
    by apply/seteqP; split=> x /= h; symmetry.
  apply: preimage_closed; first by move=> x _; exact: c.
  apply: accessible_closed_set1; apply: hausdorff_accessible.
  exact: metric_hausdorff.
Qed.

(** Source for [aer_contact_simplex_convex]: blueprint br:cor:simplex.
    Convex combinations preserve membership. *)
Lemma aer_contact_simplex_convex :
    @is_inner_convex R (R_n R n) aer_contact_simplex.
Proof.
move=> x y [hx sx] [hy sy] t ht h1; split.
- move=> i; rewrite !ffunE.
  change (0 <= (1-t) * x i + t * y i).
  by rewrite addr_ge0 ?mulr_ge0 ?subr_ge0.
- under eq_bigr do rewrite !ffunE.
  change (\sum_i ((1-t) * x i + t * y i) = 1).
  by rewrite big_split /= -!mulr_sumr sx sy !mulr1 subrK.
Qed.

(** Source for [aer_contact_simplex_bound]: blueprint br:cor:simplex.
    The Euclidean norm of a probability vector is at most one. *)
Lemma aer_contact_simplex_bound x : aer_contact_simplex x -> N x <= 1.
Proof.
move=> [hx sx]; apply: le_trans (euclidean_coordinate_lone_bound x) _.
by rewrite -sx; apply: ler_sum=> i _; rewrite ger0_norm.
Qed.
End Simplex.
