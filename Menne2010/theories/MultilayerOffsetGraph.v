(** Menne (2010), proof of Lemma 3.11, p. 385.
    The offset along T leaves the normal projection unchanged.
    The two transverse cone conditions control both directions
    of the graph correspondence with the printed factor. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardProjectionGapDecomposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetGraph.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).
Variable s : R.
Local Notation c := (Num.sqrt (1-s^+2)).

Lemma menne_3_11_transverse_normal_bound (v : E) :
  0 <= s < 1 -> N (P v) <= s*N v -> c*N v <= N (Q v).
Proof.
move=> /andP[s0 s1] bound.
have laws := projection_grassmannP T.
have py := @allard_projector_pythagoras R n P (orthogonal_projector_idempotent laws)
  (orthogonal_projector_symmetric laws) v.
change (N (P v)^+2 + N (Q v)^+2 = N v^+2) in py.
have s2 : s^+2 <= 1.
  rewrite -(@expr1n R 2).
  by apply: lerXn2r (ltW s1); [exact: s0|exact: ler01].
have C0 : 0 <= 1-s^+2 by rewrite subr_ge0.
have lhs0 : 0 <= c*N v by rewrite mulr_ge0 ?sqrtr_ge0 ?inner_norm_nonnegative.
have squared : N (P v)^+2 <= (s*N v)^+2.
  apply: lerXn2r bound; first exact: inner_norm_nonnegative.
  exact: mulr_ge0 s0 (inner_norm_nonnegative IP v).
rewrite -(@ler_pXn2r R 2) ?nnegrE ?inner_norm_nonnegative //.
rewrite exprMn sqr_sqrtr ?mulrBl ?mul1r //.
rewrite lerBlDr -{1}py -exprMn addrC lerD2l.
exact: squared.
Qed.

Theorem menne_3_11_offset_graph_bounds (x y fx fy : E) :
  0 <= s < 1 -> P (fx-x) = fx-x -> P (fy-y) = fy-y ->
  N (P (y-x)) <= s*N (y-x) -> N (P (fy-fx)) <= s*N (fy-fx) ->
  Q (fy-fx) = Q (y-x) /\ c*N (y-x) <= N (fy-fx) /\ c*N (fy-fx) <= N (y-x).
Proof.
move=> s_range shift_x shift_y bound_xy bound_f.
have normal_eq a fa : P (fa-a) = fa-a -> Q fa = Q a.
  move=> fixed.
  have zero : Q (fa-a) = 0 by rewrite orthogonal_projector_perpE fixed subrr.
  apply/eqP; rewrite -subr_eq0 -(hom_as_linearE Q) -[Q a]hom_as_linearE -linearB hom_as_linearE.
  by rewrite zero eqxx.
have map_sub u v : Q (u-v) = Q u-Q v.
  by rewrite -(hom_as_linearE Q) linearB !hom_as_linearE.
have equal_normal : Q (fy-fx) = Q (y-x).
  by rewrite !map_sub (normal_eq y fy shift_y) (normal_eq x fx shift_x).
have laws := projection_grassmannP T.
have nonexpand v : N (Q v) <= N v :=
  (@allard_projector_nonexpansion R n P (orthogonal_projector_idempotent laws)
    (orthogonal_projector_symmetric laws) v).2.
split; first exact: equal_normal.
split.
- apply: le_trans (menne_3_11_transverse_normal_bound s_range bound_xy) _.
  by rewrite -equal_normal; exact: nonexpand.
- apply: le_trans (menne_3_11_transverse_normal_bound s_range bound_f) _.
  by rewrite equal_normal; exact: nonexpand.
Qed.

End MultilayerOffsetGraph.
