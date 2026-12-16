(** OpenAI (2026), Lemma 2.7. The first ball is fixed.
    The subsequent balls have the projected point as centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From Federer Require Import IndexedBallSelection EuclideanMetricSeparability
  BallCoverMeasureBounds.

From OpenAI2026aer Require Import DescentScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentGeometry.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (b s : R) (a y : Y).
Local Notation r := (aer_scale_radius b s).

(** Source for [aer_scale_centre]: blueprint lt:config,
    eq:lt:increment-two. Take a fixed number of dyadic
    generations between successive choices of scale. *)
Definition aer_scale_centre (i : nat) := if i is 0%N then a else y.
Local Notation z := aer_scale_centre.
Hypotheses (large : 40 <= b) (sp : 0 < s) (inside : B a (s/2) y).

(** Source for [aer_radius_range]: blueprint lt:config,
    eq:lt:increment-sup. *)
Lemma aer_radius_range i : 0 < r i <= s.
Proof.
have b1 : 1 <= b by apply: (le_trans _ large); rewrite ler1n.
have bp := lt_le_trans ltr01 b1.
apply/andP; split; first exact (divr_gt0 sp (exprn_gt0 i bp)).
rewrite /aer_scale_radius ler_pdivrMr ?exprn_gt0 //.
exact (ler_peMr (ltW sp) (exprn_ege1 i b1)).
Qed.

(** Source for [aer_radius_parent]: blueprint lt:config,
    eq:lt:increment-two. *)
Lemma aer_radius_parent i : b * r i.+1 = r i.
Proof.
have bp : 0 < b by apply: (lt_le_trans _ large); rewrite ltr0n.
by rewrite aer_scale_radius_step mulrC divfK ?gt_eqF.
Qed.

(** Source for [aer_branch_interior]: blueprint lt:config,
    all support points. At every scale the point lies in the
    concentric ball of half the radius. *)
Lemma aer_branch_interior i : B (z i) (r i/2) y.
Proof.
case: i=> [|i]; first by rewrite /aer_scale_radius expr0 divr1.
by rewrite /metric_open_ball /z /= mdistxx divr_gt0 ?ltr0n //; exact (andP (aer_radius_range _)).1.
Qed.

(** Source for [aer_branch_fivefold]: blueprint lt:config,
    eq:lt:increment-two. The preceding ball contains even
    the closed fivefold dilation of the next enlargement. *)
Lemma aer_branch_fivefold i : C y (5*(4*r i.+1)) `<=` B (z i) (r i).
Proof.
move=> x cx; have high := aer_branch_interior i.
have small : 5*(4*r i.+1) <= r i / 2.
  have le := ler_wpM2r (ltW (andP (aer_radius_range i.+1)).1) large.
  rewrite aer_radius_parent in le.
  by lra.
apply: (le_lt_trans (metric_triangle (z i) y x)).
have hi := ltr_leD high (le_trans cx small).
by rewrite -splitr in hi.
Qed.

(** Source for [aer_branch_nesting]: blueprint lt:config,
    eq:lt:increment-two. Each selection enlargement is
    contained in the preceding ball. *)
Lemma aer_branch_nesting i : B y (4*r i.+1) `<=` B (z i) (r i).
Proof.
move=> x bx; apply: (@aer_branch_fivefold i x).
apply: (le_trans (ltW bx)); apply: ler_peMl; last by rewrite ler1n.
exact (mulr_ge0 (ler0n R 4) (ltW (andP (aer_radius_range _)).1)).
Qed.

(** Source for [aer_branch_enclosure]: blueprint lt:config,
    eq:lt:increment-sup. Bound every energy by the same
    total energy. *)
Lemma aer_branch_enclosure i : B (z i) (4*r i) `<=` B a (4*s).
Proof.
elim: i=> [|i ih].
- by rewrite /aer_scale_radius /z /= expr0 divr1.
move=> x bx; apply: ih.
have rx := @aer_branch_nesting i x bx.
apply: (lt_le_trans rx); apply: ler_peMl; last by rewrite ler1n.
exact (ltW (andP (aer_radius_range _)).1).
Qed.
End DescentGeometry.
