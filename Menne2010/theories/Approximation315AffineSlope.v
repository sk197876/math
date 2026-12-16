(** Menne (2010), proof of Lemma 3.15(7)(c)(d), p. 399.
    Compare the individual sheet slopes with the operator gaps of
    their tangent projections. The metric slope of the affine
    multiple point uses the largest operator norm and a factor sqrt Q. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm Hom HomInner EuclideanHomOperator.
From Menne2010 Require Import MultiplePoints AffineMultiplePoints
  AffineMetricSlope AffineOperatorComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineSlope.
Variables (R : realType) (n m Q : nat).
Local Notation F := (R_n R n).
Local Notation G := (R_n R m).
Variables (values : 'I_Q -> G) (D : 'I_Q -> Hom F G).
Local Notation op := (@euclidean_operator_norm R n m).
Local Notation slope := (menne_affine_metric_slope values D (0 : F)).
Variable L : R.
Variable gap : 'I_Q -> R.

Theorem menne_3_15_affine_slope_gap :
  0 <= L -> (slope <= L%:E)%E ->
  (forall i, 0 <= gap i <= op (D i)) ->
  (forall i, (op (D i))^+2 <= (1+(op (D i))^+2)*(gap i)^+2) ->
  exists s : R, 0 <= s /\ slope = s%:E /\
  (forall i, gap i <= s) /\
  s^+2 <= Q%:R*(1+L^+2)*(\big[Num.max/0]_i (gap i)^+2).
Proof.
move=> L0 s_le gap_le op_le.
pose M := menne_affine_max_operator_norm D.
pose B := \big[Num.max/0]_i (gap i)^+2.
have /andP [M_le sm] := menne_affine_slope_operator_comparison values D (0 : F).
have M0 : 0 <= M := bigmax_ge_id _ _ _ _.
have s0 : (0 <= slope)%E by exact: le_trans (ltac:(by rewrite lee_fin) : (0 <= M%:E)%E) M_le.
have sfin : slope \is a fin_num.
  rewrite (ge0_fin_numE s0); exact: le_lt_trans s_le (ltry _).
pose s := fine slope.
have sE : slope = s%:E := esym (fineK sfin).
have s_real0 : 0 <= s by move: s0; rewrite sE lee_fin.
have sL : s <= L by move: s_le; rewrite sE lee_fin.
have Ms : M <= s by move: M_le; rewrite sE lee_fin.
have sM : s <= Num.sqrt (Q%:R) * M by move: sm; rewrite sE lee_fin.
have DiM i : op (D i) <= M := le_bigmax _ _ i.
have iL i : op (D i) <= L := le_trans (DiM i) (le_trans Ms sL).
have B0 : 0 <= B := bigmax_ge_id _ _ _ _.
have factor0 : 0 <= 1+L^+2 by rewrite addr_ge0 ?ler01 ?sqr_ge0.
have M2 : M^+2 <= (1+L^+2)*B.
  have compare i : (op (D i))^+2 <= (1+L^+2)*B.
    have Di0 : 0 <= op (D i) := le_trans (andP (gap_le i)).1 (andP (gap_le i)).2.
    have Di2 : (op (D i))^+2 <= L^+2 by rewrite (ler_sqr Di0 L0).
    have gapB : (gap i)^+2 <= B := le_bigmax _ _ i.
    apply: le_trans (op_le i) (le_trans _ (ler_wpM2l factor0 gapB)).
    exact: (ler_wpM2r (sqr_ge0 _) (lerD (lexx 1) Di2)).
  have sqrt0 : 0 <= Num.sqrt ((1+L^+2)*B) := sqrtr_ge0 _.
  have Mbound : M <= Num.sqrt ((1+L^+2)*B).
    rewrite /M /menne_affine_max_operator_norm.
    apply/bigmax_leP; split=> // i _.
    have Di0 : 0 <= op (D i) := le_trans (andP (gap_le i)).1 (andP (gap_le i)).2.
    by rewrite -(ler_sqr Di0 sqrt0) sqr_sqrtr ?mulr_ge0 //; exact: compare.
  by rewrite -(sqr_sqrtr (mulr_ge0 factor0 B0)) (ler_sqr M0 sqrt0).
exists s; split=> //; split=> //; split.
- move=> i; exact: le_trans (andP (gap_le i)).2 (le_trans (DiM i) Ms).
- have r0 : 0 <= Num.sqrt (Q%:R)*M by rewrite mulr_ge0 ?sqrtr_ge0.
  have ds : s^+2 <= (Num.sqrt (Q%:R)*M)^+2 by rewrite (ler_sqr s_real0 r0).
  rewrite exprMn sqr_sqrtr ?ler0n // in ds.
  rewrite -mulrA.
  exact: le_trans ds (ler_wpM2l (ler0n R Q) M2).
Qed.

End AffineSlope.
