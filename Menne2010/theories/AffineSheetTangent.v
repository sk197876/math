(** Menne (2010), proof of Lemma 3.15(7)(b), p. 399.
    Near an atom at the base of a strong affine model, sheets
    with different base values are absent. All remaining sheets
    have the same linear part, whose graph is the tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities Hom FiniteCoordinates FinitePositiveRadiusCutoff
  ProductInner ProductInnerPairRegularity ProductInnerNormBounds EuclideanHomOperator HomSpaceTopology
  HilbertFormCompactness
  NormDifferentialUP TangentConeUP TangentConeClosure TangentLinearFibre.
From Menne2010 Require Import MultiplePoints AffineMultiplePoints ApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineSheetTangent.
Variables (R : realType) (n m Q : nat).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation P := [the lmodType R of (E * F)%type].
Local Notation hn := (@euclidean_inner_productP R n).
Local Notation hm := (@euclidean_inner_productP R m).
Local Notation hp := (product_inner_productP hn hm).
Local Notation N := (inner_norm hp).
Local Notation NE := (inner_norm hn).
Local Notation NF := (inner_norm hm).
Local Notation XE := (inner_metric_space hn).
Local Notation XF := (inner_metric_space hm).
Variables (values : 'I_Q -> F) (linear : 'I_Q -> Hom E F) (a : E).
Local Notation graph := (@menne_qvalued_graph XE XF Q setT
  (fun y => menne_affine_multiple_point values linear (y-a))).
Hypothesis strong : menne_equal_base_linear_parts values linear.

Local Lemma graph_atoms z :
  graph z <-> exists j, z.2 = values j + linear j (z.1-a).
Proof.
split.
- move=> [_ /menne_qpoint_supportE/tnthP [j ->]].
  by exists j; rewrite tnth_mktuple.
- move=> [j atom]; split; first exact: I.
  apply/menne_qpoint_supportE; apply/tnthP.
  by exists j; rewrite tnth_mktuple; exact: atom.
Qed.

Local Lemma join_normE : @menne_join_norm R n m = N.
Proof.
apply: funext=> z; symmetry.
apply: inner_norm_value; first exact: sqrtr_ge0.
by rewrite /menne_join_norm sqr_sqrtr ?addr_ge0 ?sqr_ge0 // !inner_norm_sqr product_innerE.
Qed.

(** Source for [menne_3_15_affine_sheet_tangent]: Menne (2010),
    proof of Lemma 3.15(7)(b), p. 399. The tangent at the base
    of the affine model is the graph of any sheet passing through
    the atom. *)
Theorem menne_3_15_affine_sheet_tangent (i : 'I_Q) :
  norm_tangent_cone (@menne_join_norm R n m) graph (a, values i) =
    [set z : P | z.2 = linear i z.1].
Proof.
pose z0 := (a, values i).
pose sheet := [set z : P | z.2 = values i + linear i (z.1-a)].
have norm_first (z : P) := product_inner_first_norm_bound hn hm z.
have norm_second (z : P) := product_inner_second_norm_bound hn hm z.
have neighbourhood j : exists e : R, 0 < e /\
    forall t, 0 < t < e -> forall z : P, N (z-z0) < t ->
      z.2 = values j + linear j (z.1-a) -> sheet z.
  case: (pselect (values j = values i))=> equal.
  - exists 1; split; first exact: ltr01.
    by move=> t _ z _; rewrite equal (@strong j i equal).
  set c := euclidean_operator_norm (linear j).
  have c0 : 0 <= c by exact: hom_operator_norm_nonnegative.
  have one_c : 0 < 1+c by exact: (ltr_pwDl ltr01 c0).
  pose gap := NF (values j-values i).
  have gap0 : 0 < gap by rewrite /gap inner_norm_gt0 subr_eq0; apply/eqP.
  exists (gap / (1+c)); split; first by rewrite divr_gt0.
  move=> t /andP [_ small] z near atom_z; exfalso.
  have idiff : values j-values i = (z.2-values i) - linear j (z.1-a).
    by rewrite atom_z (addrAC (values j)) addrK.
  have gap_le : gap <= (1+c) * N (z-z0).
    rewrite /gap idiff.
    have triangle := @inner_norm_triangle R _ (@euclidean_inner_product R m) hm
      (z.2-values i) (-(linear j (z.1-a))).
    rewrite inner_normN in triangle.
    apply: le_trans triangle _.
    rewrite mulrDl mul1r.
    apply: lerD; first exact: norm_second (z-z0).
    apply: le_trans (hom_operator_norm_bound hn hm (@coordinate_basisP R n) (linear j) (z.1-a)) _.
    change (c * NE (z.1-a) <= c * N (z-z0)).
    exact (ler_wpM2l c0 (norm_first (z-z0))).
  have gap_lt : (1+c) * N (z-z0) < gap.
    by rewrite mulrC -ltr_pdivlMr //; exact: lt_trans near small.
  by move: gap_lt; rewrite ltNge gap_le.
have [delta [delta0 near_all]] := @finite_common_positive_radius_bound R
  [the finType of 'I_Q]
  (fun j t => forall z : P, N (z-z0) < t ->
    z.2 = values j + linear j (z.1-a) -> sheet z) neighbourhood.
have delta2 : 0 < delta/2 < delta.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  rewrite ltr_pdivrMr ?ltr0n //; lra.
have common : forall z : P, N (z-z0) < delta/2 -> (graph z <-> sheet z).
  move=> z near; split.
  - by move/graph_atoms=> [j eq]; exact: near_all _ delta2 j z near eq.
  - by move=> hz; apply/graph_atoms; exists i.
rewrite join_normE.
rewrite (@norm_tangent_local_agreement R P N
  graph sheet z0 (delta/2) (andP delta2).1 common).
pose p := @product_first_projection_hom R E F.
pose q := @product_second_projection_hom R E F.
pose D := (q - hom_comp (linear i) p : Hom P F).
have D_eval (z : P) : D z = z.2-linear i z.1.
  change (q z - (hom_comp (linear i) p) z = z.2 - linear i z.1).
  by rewrite hom_compE.
have bounded_D : norm_bounded_linear N NF D.
  pose c := euclidean_operator_norm (linear i).
  have c0 : 0 <= c by exact: hom_operator_norm_nonnegative.
  exists (1+c); split; first by rewrite addr_ge0.
  move=> z; rewrite D_eval.
  have triangle := @inner_norm_triangle R _ (@euclidean_inner_product R m) hm
    z.2 (-(linear i z.1)).
  rewrite inner_normN in triangle.
  apply: le_trans triangle _.
  rewrite mulrDl mul1r.
  apply: lerD; first exact: norm_second z.
  apply: le_trans (hom_operator_norm_bound hn hm (@coordinate_basisP R n) (linear i) z.1) _.
  change (c * NE z.1 <= c * N z).
  have first_bound : NE z.1 <= N z := norm_first z.
  exact: (ler_wpM2l c0 first_bound).
have sheetE : sheet = [set z : P | D z = D z0].
  apply/seteqP; split=> z.
  - change (z.2 = values i + linear i (z.1-a) -> D z = D z0).
    move=> hz; rewrite (D_eval z) (D_eval z0).
    change (z.2-linear i z.1 = values i-linear i a).
    rewrite hz [linear i (_-_)]linearB /=.
    by rewrite [linear i z.1 - linear i a]addrC addrA addrK.
  - change (D z = D z0 -> z.2 = values i + linear i (z.1-a)).
    rewrite (D_eval z) (D_eval z0).
    change (z.2-linear i z.1 = values i-linear i a -> z.2 = values i + linear i (z.1-a)).
    move=> eq; rewrite [linear i (_-_)]linearB /=.
    have h := congr1 (fun w : F => w + linear i z.1) eq.
    by move: h; rewrite subrK -addrA [(-linear i a + _)]addrC.
rewrite sheetE (@norm_tangent_linear_fibre R P F N NF
  (inner_norm_real_norm hp) (inner_norm_real_norm hm) D z0 bounded_D).
apply/seteqP; split=> z.
- change (D z = 0 -> z.2 = linear i z.1).
  rewrite D_eval=> hz; apply/eqP.
  by rewrite -subr_eq0 hz eqxx.
- change (z.2 = linear i z.1 -> D z = 0).
  by move=> he; rewrite D_eval he subrr.
Qed.

End AffineSheetTangent.
