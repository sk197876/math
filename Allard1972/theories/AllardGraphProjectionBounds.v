(** Allard (1972), 8.9(5), pp. 473–474.
    Compare the two projections to their graphs. The original maps
    on the range of S are represented by their zero extensions on
    the orthogonal complement of that range. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomOperator
  InnerMetric InnerNorm InnerNormInequalities Hom TensorUP Bilinear
  HomSpaceTopology FiniteCoordinates RealNormUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors
  AllardProjectionGapDecomposition AllardProjectionDifferenceNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphProjectionBounds.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation GA := (projection_grassmann R n k).
Local Notation P S := (set_val S : H).
Local Notation perp S := (Id-P S).

Local Lemma allard_projector_perpE (S : GA) (x : E) : perp S x = x-P S x.
Proof. by rewrite (linB (hom_eval_linear x)) hom_of_linearE. Qed.

Local Lemma allard_graph_projection_norm_bound (f : H) (x : E) : N (f x) <= ON f * N x.
Proof.
exact (@hom_operator_norm_bound R E E _ _ IP IP n _ (@coordinate_basisP R n) f x).
Qed.

Local Lemma allard_graph_projection_norm_squared (f : H) (x : E) :
  N (f x)^+2 <= (ON f)^+2 * (N x)^+2.
Proof.
have on0 := @hom_operator_norm_nonnegative R E E _ _ IP IP n _ (@coordinate_basisP R n) f.
rewrite -exprMn (ler_sqr (inner_norm_nonnegative IP _) (mulr_ge0 on0 (inner_norm_nonnegative IP _))).
exact: allard_graph_projection_norm_bound f x.
Qed.

Variables S S1 S2 : GA.
Variables e1 e2 : H.
Hypotheses (domain1 : forall x, e1 (P S x) = e1 x) (domain2 : forall x, e2 (P S x) = e2 x)
  (image1 : forall x, P S (e1 x) = 0) (image2 : forall x, P S (e2 x) = 0).
Hypotheses (graph1 : forall x, P S1 x = x <-> exists y, P S y = y /\ x = y+e1 y)
  (graph2 : forall x, P S2 x = x <-> exists y, P S y = y /\ x = y+e2 y).
Local Notation D := (e1-e2).
Local Notation G := (P S1-P S2).
Local Notation a := (ON (P S1-P S)).
Local Notation b := (ON e2).
Local Notation g := (ON G).

(** The two inequalities of Allard 8.9(5), with the original
    operator norms and the original order of the two slopes. *)
Theorem allard_8_9_5 :
  g <= ON D /\ (1-a^+2)*(ON D)^+2 <= (1+b^+2)*g^+2.
Proof.
pose H1 x := P S x + e1 x.
pose H2 x := P S x + e2 x.
have laws := projection_grassmannP S.
have laws1 := projection_grassmannP S1.
have laws2 := projection_grassmannP S2.
have S_id := orthogonal_projector_idempotent laws.
have S1_id := orthogonal_projector_idempotent laws1.
have S2_id := orthogonal_projector_idempotent laws2.
have S_nc x := allard_projector_nonexpansion S_id (orthogonal_projector_symmetric laws) x.
have S1_nc x := allard_projector_nonexpansion S1_id (orthogonal_projector_symmetric laws1) x.
have S2_nc x := allard_projector_nonexpansion S2_id (orthogonal_projector_symmetric laws2) x.
have H1_fixed x : P S1 (H1 x) = H1 x.
  apply/graph1; exists (P S x); first by split; rewrite ?S_id ?domain1.
have H2_fixed x : P S2 (H2 x) = H2 x.
  apply/graph2; exists (P S x); first by split; rewrite ?S_id ?domain2.
have Hdiff x : H1 x-H2 x = D x.
  by rewrite /H1 /H2 opprD addrACA subrr add0r (linB (hom_eval_linear x)).
have [_ _ gap_eq _ _] := allard_8_9_3 laws1 laws2.
split.
- rewrite gap_eq.
  apply: hom_operator_norm_least; first exact: hom_operator_norm_nonnegative.
  move=> x; rewrite hom_compE.
  have [y [fixed_y graph_y]] := (graph1 _).1 (S1_id x).
  have H1_y : H1 y = P S1 x by rewrite /H1 fixed_y -graph_y.
  have perp_H2 : perp S2 (H2 y) = 0 by rewrite allard_projector_perpE H2_fixed subrr.
  have along_graph : perp S2 (D y) = perp S2 (H1 y) - perp S2 (H2 y).
    by rewrite -Hdiff [perp S2 (_-_)]linearB.
  have position : perp S2 (P S1 x) = perp S2 (D y).
    by rewrite along_graph perp_H2 subr0 H1_y.
  rewrite position.
  apply: le_trans (S2_nc (D y)).2 (le_trans (allard_graph_projection_norm_bound D y) _).
  apply: ler_wpM2l; first exact: hom_operator_norm_nonnegative.
  have projection_y : P S (P S1 x) = y.
    by rewrite graph_y [P S (_+_)]linearD /= fixed_y image1 addr0.
  rewrite -projection_y; exact: le_trans (S_nc (P S1 x)).1 (S1_nc x).1.
have perp_D x : perp S1 (D x) = G (H2 x).
  have zero : perp S1 (H1 x) = 0 by rewrite allard_projector_perpE H1_fixed subrr.
  rewrite -Hdiff [perp S1 (_-_)]linearB.
  change (perp S1 (H1 x)-perp S1 (H2 x) = G (H2 x)).
  rewrite zero allard_projector_perpE sub0r opprB.
  by rewrite [G _](linB (hom_eval_linear _)) H2_fixed.
have S_D x : perp S (D x) = D x.
  by rewrite allard_projector_perpE [D _](linB (hom_eval_linear x)) [P S (_-_)]linearB /= image1 image2 subrr subr0.
have [_ oriented _ _ _] := allard_8_9_3 laws1 laws.
have a1 : a <= 1.
  rewrite oriented.
  apply: hom_operator_norm_least; first exact: ler01.
  by move=> x; rewrite hom_compE mul1r; exact: le_trans (S1_nc (perp S x)).1 (S_nc x).2.
have a0 : 0 <= a by exact: hom_operator_norm_nonnegative.
have one_sq : (1:R)^+2 = 1 := expr1n _ 2.
have A0 : 0 <= 1-a^+2 by rewrite subr_ge0 -[1 in leRHS]one_sq (ler_sqr a0 ler01).
have B0 : 0 <= (1+b^+2)*g^+2.
  exact: mulr_ge0 (addr_ge0 ler01 (sqr_ge0 b)) (sqr_ge0 g).
have squared x : (1-a^+2)*N (D x)^+2 <= (1+b^+2)*g^+2*N x^+2.
  have lower_piece := allard_graph_projection_norm_squared G (H2 x).
  rewrite -perp_D in lower_piece.
  have upper_piece := allard_graph_projection_norm_squared (hom_comp (P S1) (perp S)) (D x).
  rewrite hom_compE S_D -oriented in upper_piece.
  have H2_mass : N (H2 x)^+2 = N (P S x)^+2+N (e2 x)^+2.
    have hp := allard_projector_pythagoras S_id (orthogonal_projector_symmetric laws) (H2 x).
    have Sv : P S (H2 x) = P S x by rewrite /H2 [P S (_+_)]linearD /= S_id image2 addr0.
    have Svp : perp S (H2 x) = e2 x.
      by rewrite allard_projector_perpE Sv /H2 [P S x + e2 x]addrC addrK.
    change (N (P S (H2 x))^+2+N (perp S (H2 x))^+2 = N (H2 x)^+2) in hp.
    rewrite Sv Svp in hp.
    exact: esym hp.
  have h2 := allard_graph_projection_norm_squared e2 x.
  have h1 : N (P S x)^+2 <= N x^+2.
    by rewrite (ler_sqr (inner_norm_nonnegative IP _) (inner_norm_nonnegative IP _)); exact: (S_nc x).1.
  have hH : N (H2 x)^+2 <= (1+b^+2)*N x^+2.
    by rewrite H2_mass mulrDl mul1r; exact: lerD h1 h2.
  have nonneg_g : 0 <= g^+2 by exact: sqr_ge0.
  have hh := le_trans lower_piece (ler_wpM2l nonneg_g hH).
  have hp := allard_projector_pythagoras S1_id (orthogonal_projector_symmetric laws1) (D x).
  rewrite mulrBl mul1r; nra.
pose F := Num.sqrt (1-a^+2) *: D.
have F_norm : ON F <= Num.sqrt ((1+b^+2)*g^+2).
  apply: hom_operator_norm_least; first exact: sqrtr_ge0.
  move=> x; rewrite /F [(_ *: D) x]hom_scaleE inner_normZ ger0_norm ?sqrtr_ge0 //.
  have lhs0 := mulr_ge0 (sqrtr_ge0 (1-a^+2)) (inner_norm_nonnegative IP (D x)).
  have rhs0 := mulr_ge0 (sqrtr_ge0 ((1+b^+2)*g^+2)) (inner_norm_nonnegative IP x).
  by rewrite -(ler_sqr lhs0 rhs0) !exprMn !sqr_sqrtr //; exact: squared.
have op_norm := @euclidean_operator_norm_is_norm R n n.
have scaled : ON F = Num.sqrt (1-a^+2)*ON D.
  by rewrite /F (real_seminorm_scale op_norm.1) ger0_norm ?sqrtr_ge0.
rewrite scaled in F_norm.
have lhs0 : 0 <= Num.sqrt (1-a^+2)*ON D.
  by rewrite mulr_ge0 ?sqrtr_ge0 ?hom_operator_norm_nonnegative.
by move: (lerXn2r 2 lhs0 (sqrtr_ge0 _) F_norm); rewrite exprMn !sqr_sqrtr.
Qed.

End GraphProjectionBounds.
