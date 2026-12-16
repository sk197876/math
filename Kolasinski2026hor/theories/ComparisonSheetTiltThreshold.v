(** Kolasiński, Lemma 9.3. The sum of the sheet errors controls
    the affine slope. If that slope exceeds the threshold, some
    sheet has tilt exceeding the rescaled threshold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanHomOperator HomSpaceTopology.
From Menne2010 Require Import AffineMetricSlope.
From MK2 Require Import ComparisonSheetSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetTiltThreshold.
Variables (R : realType) (k l Q : nat).
Local Notation E d := (R_n R d).
Local Notation op := (@euclidean_operator_norm R k l).
Variables (b : 'I_Q -> E l) (D : 'I_Q -> Hom (E k) (E l)) (tilt : 'I_Q -> R).
Local Notation slope := (fine (menne_affine_metric_slope b D (0:E k))).
Local Notation scale := (Num.sqrt (2*(Q%:R : R))).

Theorem mk2_9_3_affine_tilt_threshold (s : R) :
  (0 < Q)%N -> 0 < s -> (forall j, 0 <= tilt j) ->
  (forall j, (op (D j))^+2 <= 2*(tilt j)^+2) ->
  s < slope -> exists j, s < scale*tilt j.
Proof.
move=> Q0 s0 nonnegative estimate high.
have number0 : 0 < (Q%:R : R) by rewrite ltr0n.
have scale0 : 0 < scale by rewrite sqrtr_gt0 mulr_gt0 ?ltr0n.
case: (pselect (exists j, s < scale*tilt j))=> // none.
exfalso.
have low j : scale*tilt j <= s.
  rewrite leNgt; apply/negP=> high_j.
  exact: none (ex_intro _ j high_j).
have square_bound j : (op (D j))^+2 <= s^+2/Q%:R.
  apply: le_trans (estimate j) _.
  have square := lerXn2r 2 (mulr_ge0 (ltW scale0) (nonnegative j)) (ltW s0) (low j).
  rewrite exprMn sqr_sqrtr ?mulr_ge0 ?ler0n // in square.
  rewrite ler_pdivlMr // [2*(tilt j)^+2*Q%:R]mulrAC.
  exact square.
have total : \sum_j (op (D j))^+2 <= s^+2.
  have scale_back : \sum_(j < Q) (s^+2/Q%:R) = s^+2.
    rewrite sumr_const card_ord -(mulr_natr (s^+2/Q%:R) Q).
    exact: (divfK (lt0r_neq0 number0) _).
  rewrite -[in leRHS]scale_back; apply: ler_sum=> j _.
  exact: square_bound.
have affine_bound := mk2_9_3_affine_operator_slope b D (0:E k).
have affine0 : (0 <= menne_affine_metric_slope b D (0:E k))%E :=
  (andP (menne_affine_metric_slope_hilbert_upper b D (0:E k))).1.
have finite : menne_affine_metric_slope b D (0:E k) \is a fin_num.
  rewrite (ge0_fin_numE affine0); exact: le_lt_trans affine_bound (ltry _).
have bound := ler_wsqrtr total.
rewrite sqrtr_sqr (ger0_norm (ltW s0)) in bound.
have le_slope : slope <= s.
  apply: le_trans _ bound.
  by move: affine_bound; rewrite -(fineK finite) lee_fin.
by move: (lt_le_trans high le_slope); rewrite ltxx.
Qed.

End ComparisonSheetTiltThreshold.
