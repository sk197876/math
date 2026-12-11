(** Giusti (2003), Lemma 8.1 and Proposition 10.1, pp. 262–263, 351.
    A unit directional derivative of a cutoff field has its square
    moment bounded by the square moment of the full gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates EuclideanHomInnerCharts EuclideanHomCompositionBound EuclideanHomOperator HomSpaceTopology
  InnerNorm HilbertFormCompactness MeasureUP MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  ExtendedRealOrderLimit RealErrorOrderLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryDirectionalMoment.
Variables (R : realType) (m k : nat) (T : choiceType).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Variable e : X.
Hypothesis he : NX e <= 1.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation SqH P := (fun x => (NH (P x))^+2).
Local Notation SqY P := (fun x => (NY (P x e))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Lemma giusti_8_1_unit_direction_square_moment (P : T -> H) a :
  is_measure_measurable_function mu (real_total_integrand (SqY P)) -> I (SqH P) a ->
  exists b, I (SqY P) b /\ 0 <= b <= a.
Proof.
move=> hMeas hA.
have hDom x : `|SqY P x| <= SqH P x.
  rewrite (ger0_norm (sqr_ge0 _)) (ler_sqr (inner_norm_nonnegative hY _) (inner_norm_nonnegative hH _)).
  have h := @hom_operator_norm_bound R X Y _ _ hX hY m (@coordinate_basis R m) (@coordinate_basisP R m) (P x) e.
  change (is_true (NY (P x e) <= euclidean_operator_norm (P x)*NX e)) in h.
  apply: le_trans h _.
  have hOp0 : 0 <= euclidean_operator_norm (P x) by rewrite /euclidean_operator_norm; exact: hom_operator_norm_nonnegative.
  have h' := @ler_wpM2l R (euclidean_operator_norm (P x)) hOp0 _ _ he.
  rewrite mulr1 in h'.
  exact: le_trans h' (euclidean_operator_le_hilbert_norm (P x)).
have [b [hb hB]] := @real_total_dominated_integral R T mu hm _ _ _ hMeas hA hDom.
have h0 := @total_integral_nonnegative R T mu (SqY P) b%:E hm (fun x => sqr_ge0 _) hb.
rewrite lee_fin in h0.
exists b; split=> //; apply/andP; split=> //.
by rewrite (ger0_norm h0) in hB.
Qed.

Theorem giusti_8_1_unit_direction_square_limit (P : nat -> T -> H) (a : nat -> R) :
  (forall j, is_measure_measurable_function mu (real_total_integrand (SqY (P j)))) ->
  (forall j, I (SqH (P j)) (a j)) -> Lim a ->
  exists b : nat -> R, (forall j, I (SqY (P j)) (b j) /\ 0 <= b j <= a j) /\ Lim b.
Proof.
move=> hM hI hLim.
have hEach j := @giusti_8_1_unit_direction_square_moment (P j) (a j) (hM j) (hI j).
have [b hb] := choice hEach.
exists b; split=> //.
have hE j : `|b j-0| <= a j by rewrite subr0 (ger0_norm (andP (hb j).2).1); exact: (andP (hb j).2).2.
exact: (@real_integral_error_comparison_limit R b a 0 hE hLim).
Qed.
End BoundaryDirectionalMoment.
