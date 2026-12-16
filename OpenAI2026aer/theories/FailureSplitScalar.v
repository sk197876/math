(** OpenAI (2026), Lemma 7.2. A pointwise form of the first moment test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerProductUP InnerProductLaws Bilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitScalar.
Variable R : realType.

(** Source for [aer_failure_split_scalar]: blueprint ce:failed,
    after eq:ce:limits. Absorb the relative errors from
    the graph and the normal frame in the second moment. *)
Lemma aer_failure_split_scalar (h z c b e : R) :
    0 <= h -> h <= z -> z <= 2*h -> z <= b -> 0 <= e ->
    z^+2 <= c + (h/8+e)*z -> h^+2/2 <= c+b*e.
Proof.
move=> hn low high cap en pair.
have zn := le_trans hn low.
have first : h/8*z <= h^+2/4.
  apply: le_trans (ler_wpM2l (divr_ge0 hn (ler0n R 8)) high) _.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; field.
have second := ler_wpM2r en cap.
have lo := lerXn2r 2 hn zn low.
have nn := sqr_ge0 h.
rewrite mulrDl [e*z]mulrC in pair; lra.
Qed.

Variable l : nat.
Local Notation IP := (@euclidean_inner_productP R l).
Local Notation E := (R_n R l).
Local Notation N := (inner_norm IP).
Local Notation B := (@euclidean_inner_product R l).

(** Source for [aer_failure_split_pairing]: blueprint ce:failed
    and eq:ce:moment. The vector c is fixed throughout
    the ball. Integrate its pairing with the vertical
    displacement instead of selecting a component. *)
Theorem aer_failure_split_pairing (h b e u : R) (c y : E) :
    0 <= h -> h <= N y -> N y <= 2*h -> N y <= b ->
    0 <= e -> N (y-c) <= h/8+e -> 0 <= u <= 1 ->
    h^+2/2*u <= B c y*u+b*e.
Proof.
move=> hn low high cap en close /andP[un u1].
have nn := inner_norm_nonnegative IP y.
have bound := le_trans (le_trans (ler_norm (B (y-c) y))
  (inner_cauchy IP (y-c) y)) (ler_wpM2r nn close).
have pair : (N y)^+2 <= B c y+(h/8+e)*N y.
  rewrite inner_norm_sqr.
  by rewrite (bilBl (inner_bilinear IP)) in bound; lra.
have first := aer_failure_split_scalar hn low high cap en pair.
apply: le_trans (ler_wpM2r un first) _.
by rewrite mulrDl lerD2l; exact (ler_piMr (mulr_ge0 (le_trans nn cap) en) u1).
Qed.
End FailureSplitScalar.
