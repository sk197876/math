(** Gilbarg and Trudinger (2001), §7.5 and (7.44).
    The approximating first derivative families converge in the
    Lebesgue norm of their Euclidean gradient lengths. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  MeasureRestriction TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  SymmetricMultiIndices.
From GT2001 Require Import SobolevSpaces SobolevComponentNorm SobolevGradientLength.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TraceGradient.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Variable U : set XT.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation D1 := (@sobolev_derivatives R n 1).

Definition gt_one_coordinate_multiindex (i : 'I_n) : symmetric_indices n 1.
Proof.
pose a : {ffun 'I_n -> 'I_2} := [ffun j => if j == i then ord_max else ord0].
refine (@Sub _ _ _ a _).
have ha j : a j = (if j == i then ord_max else ord0 : 'I_2).
  by rewrite /a ffunE.
have he : (\sum_(j < n) val (a j))%N = 1%N.
  have hZero : (\sum_(j < n | j != i) val (a j))%N = 0%N.
    by apply: big1=> j hj; rewrite ha (negbTE hj).
  by rewrite (bigD1 i) //= ha eqxx hZero addn0.
by rewrite he.
Defined.

Definition gt_first_order_gradient (D : D1) (x : X) : X :=
  [ffun i => D ord_max (gt_one_coordinate_multiindex i) x].

Local Notation length D := (fun x : X => inner_norm hX (gt_first_order_gradient D x)).

Lemma gt_first_order_gradient_length_lp (D : D1) :
  (forall (i : 'I_2) (a : symmetric_indices n i), L (D i a)) ->
  L (length D).
Proof.
move=> hD.
apply: (@gt_sobolev_gradient_length_lp R T n mu hm p hp)=> i.
have he : (fun x : T => gt_first_order_gradient D x i) =
    (D ord_max (gt_one_coordinate_multiindex i)).
  by apply: funext=> x; rewrite /gt_first_order_gradient ffunE.
by rewrite he; exact: hD.
Qed.

Theorem gt_7_22_gradient_length_error (D E : D1) (e : R) :
  (forall (i : 'I_2) (a : symmetric_indices n i), L (D i a)) ->
  (forall (i : 'I_2) (a : symmetric_indices n i), L (E i a)) ->
  (sobolev_norm U p (fun i a x => (D i a x - E i a x)%R) <= e%:E)%E ->
  N (fun x => length D x - length E x) <= n%:R * e.
Proof.
move=> hD hE hError.
have heA i (A : D1) : (fun x : T => gt_first_order_gradient A x i) =
    (A ord_max (gt_one_coordinate_multiindex i)).
  by apply: funext=> x; rewrite /gt_first_order_gradient ffunE.
have hF i : L (fun x : T => gt_first_order_gradient D x i).
  by rewrite heA; exact: hD.
have hG i : L (fun x : T => gt_first_order_gradient E x i).
  by rewrite heA; exact: hE.
have h := @gt_sobolev_gradient_length_difference R T n mu hm p hp _ _ hF hG.
apply: le_trans h _.
have hConst : (\sum_(i : 'I_n) e) = n%:R * e by rewrite sumr_const card_ord mulr_natl.
rewrite -hConst.
apply: ler_sum=> i _.
pose a := gt_one_coordinate_multiindex i.
pose F (j : 'I_2) (b : symmetric_indices n j) x := D j b x - E j b x.
have hFL j b : L (F j b).
  exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ (hD j b) (hE j b)).
have hN := @gt_7_22_component_norm R n 1 U p hp F hFL ord_max a.
have hNE := @finite_total_scalar_lp_norm_exact R T mu hm p%:E _ (hFL ord_max a).
have hComp := le_trans hN hError.
rewrite -hNE lee_fin in hComp.
have hEq : (fun x : T => gt_first_order_gradient D x i - gt_first_order_gradient E x i) =
    F ord_max a.
  by apply: funext=> x; rewrite /gt_first_order_gradient !ffunE.
by rewrite hEq.
Qed.
End TraceGradient.
