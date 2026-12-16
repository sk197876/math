(** Menne (2010), proof of Lemma 3.15(7)(b), p. 399.
    In ambient coordinates the chart of a sheet u is
    y ↦ π* y + σ* u(y). Its derivative is the graph of Du. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities Hom LipschitzUP MetricBiLipschitzUP HilbertFormCompactness
  NormDifferentialUP NormDifferentialLinear NormOpenDomainLaws NormSourceChart
  NormDifferentialArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SheetChart.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation F := (R_n R n).
Local Notation G := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation IF := (@euclidean_inner_productP R n).
Local Notation IG := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space IF).
Local Notation Z := (inner_metric_space IG).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm IF).
Local Notation NZ := (inner_norm IG).
Variables (p : Hom E F) (q : Hom E G) (j : Hom F E) (k : Hom G E).
Hypotheses (pj : forall y, p (j y) = y) (pk : forall z, p (k z) = 0)
  (qj : forall y, q (j y) = 0) (qk : forall z, q (k z) = z).
Hypotheses (j_norm : forall y, NX (j y) = NY y) (k_norm : forall z, NX (k z) = NZ z).
Variable u : Y -> Z.
Local Notation chart := (fun y : Y => (j y + k (u y) : X)).
Local Notation derivative D := (j + hom_comp k D).

(** Source for [menne_3_15_sheet_chart_bilipschitz]: Menne (2010),
    3.14 and 3.15(7)(b). Projection onto the base is the inverse
    of the chart, with Lipschitz constant one. *)
Lemma menne_3_15_sheet_chart_bilipschitz (L : R) :
  is_metric_lipschitz_bound setT u L ->
  is_metric_lipschitz_bound setT (fun x : X => (p x : Y)) 1 ->
  is_metric_bilipschitz_bound setT chart (2+L).
Proof.
move=> [L0 lip_u] [_ lip_p].
have c1 : 1 <= 2+L by lra.
have inverse y : p (chart y) = y.
  by rewrite [p _]linearD /= pj pk addr0.
split.
  split; first by apply: le_trans c1; exact: ler01.
  move=> y z _ _.
  rewrite inner_metric_distanceE opprD addrACA -![j _ - _]linearB -![k _ - _]linearB.
  apply: le_trans (inner_norm_triangle _ _ _) _.
  rewrite j_norm k_norm -!inner_metric_distanceE mulrDl.
  have compare := lip_u y z Logic.I Logic.I.
  apply: le_trans (lerD (lexx _) compare) _.
  apply: lerD; last exact: lexx _.
  have one_two : (1 : R) <= 2 by rewrite ler1n.
  by have h := ler_wpM2r (mdist_ge0 y z) one_two; move: h; rewrite mul1r.
move=> y z _ _.
have bound := lip_p (chart y) (chart z) Logic.I Logic.I.
rewrite !inverse mul1r in bound.
apply: le_trans bound _.
by have h := ler_wpM2r (mdist_ge0 (chart y) (chart z)) c1; move: h; rewrite mul1r.
Qed.

(** Source for [menne_3_15_sheet_chart_differential]: Menne (2010),
    proof of 3.15(7)(b), p. 399. The derivative projects onto
    the identity and onto the derivative of the sheet. *)
Theorem menne_3_15_sheet_chart_differential (y : Y) (D : Hom F G) :
  has_norm_differential NY NZ setT u y D ->
  [ /\ has_norm_differential NY NX setT chart y (derivative D),
    injective (derivative D) &
    [set (p x, q x) | x in range (derivative D)] =
      [set z : F * G | z.2 = D z.1] ].
Proof.
move=> ordinary.
have bounded_j : norm_bounded_linear NY NX j.
  by exists 1; split; [exact: ler01|move=> z; rewrite j_norm mul1r].
have bounded_k : norm_bounded_linear NZ NX k.
  by exists 1; split; [exact: ler01|move=> z; rewrite k_norm mul1r].
have linear_part := @norm_differential_linear R F E NY NX
  (inner_norm_real_norm IF) (inner_norm_real_norm IP) setT y j
  (@norm_full_domain_interior R F NY y) bounded_j.
have nonlinear_part := @norm_differential_linear_postcompose R F G E NY NZ NX
  (inner_norm_real_norm IF) (inner_norm_real_norm IG) (inner_norm_real_norm IP)
  setT u y D k ordinary bounded_k.
have deriv_p w : p (derivative D w) = w.
  by rewrite hom_addE hom_compE [p _]linearD /= pj pk addr0.
have deriv_q w : q (derivative D w) = D w.
  by rewrite hom_addE hom_compE [q _]linearD /= qj qk add0r.
split.
- exact: (@norm_differential_add R F E NY NX (inner_norm_real_norm IP) setT
    (fun x => j x) (fun x => k (u x)) y j (hom_comp k D) linear_part nonlinear_part).
- by move=> a b eq; rewrite -[a]deriv_p -[b]deriv_p eq.
- apply/seteqP; split.
  + by move=> z [x [w _ <-] <-]; rewrite /= deriv_p deriv_q.
  + move=> [a b] /= ->; exists (derivative D a); first by exists a.
    by rewrite deriv_p deriv_q.
Qed.

End SheetChart.
