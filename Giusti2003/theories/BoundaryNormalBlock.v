(** Giusti (2003), Theorem 10.3, p. 353, and the argument for (10.12).
    Separate the term with two normal derivatives in (10.10). The
    coefficient of this term is the elliptic symbol in the unit normal
    direction. Its inverse bounds the remaining second derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerProductUP
  InnerNorm Hom FiniteCoordinates CoordinateProjection SymmetricForms EllipticSystemForms EllipticSymbolOperator
  EllipticSymbolInverse EuclideanHomInnerCharts HilbertFormCompactness SymmetricOperatorNorm
  SphereIntegralParametric.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryNormal.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NY := (inner_norm hY).
Local Notation e := (@coordinate_basis R n.+1).
Variable A : S_m H R^o 2.
Local Notation B := (elliptic_symbol_block A).
Local Notation S := (elliptic_symbol A (e ord0)).

Definition giusti_10_3_tangential_contribution
    (second : 'I_n.+1 -> 'I_n.+1 -> Y) : Y :=
  (\sum_(j < n) B ord0 (lift ord0 j) (second ord0 (lift ord0 j))) +
  (\sum_(i < n) \sum_(j < n.+1) B (lift ord0 i) j (second (lift ord0 i) j)).

Lemma giusti_10_3_normal_symbol y : S y = B ord0 ord0 y.
Proof.
have eOne : e ord0 ord0 = (1:R) by rewrite /coordinate_basis ffunE eqxx.
have eZero (i : 'I_n) : e ord0 (lift ord0 i) = (0:R).
  by rewrite /coordinate_basis ffunE lift_eqF.
rewrite elliptic_symbol_decomposition [in LHS]big_ord_recl /=.
rewrite [X in _+X=_]big1; last first.
  move=> i _; apply: big1=> j _.
  by rewrite eZero mul0r scale0r.
rewrite addr0 [in LHS]big_ord_recl /= eOne mulr1 scale1r.
rewrite [X in _+X=_]big1 ?addr0//.
by move=> i _; rewrite eZero mulr0 scale0r.
Qed.

Lemma giusti_10_3_normal_symbol_coordinates (w : Y) (j : 'I_k) :
  S w j = \sum_(b < k) elliptic_coefficient A ord0 j ord0 b * w b.
Proof.
rewrite giusti_10_3_normal_symbol.
change ((elliptic_symbol_block_fun A ord0 ord0 w) j =
  \sum_(b < k) elliptic_coefficient A ord0 j ord0 b * w b).
rewrite /elliptic_symbol_block_fun sum_ffunE.
apply: eq_bigr=> b _.
have hOne : @coordinate_basis R k j j = 1 by rewrite /coordinate_basis ffunE eqxx.
rewrite sum_ffunE (bigD1 j) //= ffunE hOne scalar_scaleE mulr1.
rewrite big1 ?addr0; last first.
  move=> l hl.
  have hZero : @coordinate_basis R k l j = 0 by rewrite /coordinate_basis ffunE eq_sym (negbTE hl).
  by rewrite ffunE hZero scaler0.
rewrite euclidean_inner_basis.
exact: (congr1 (fun z : R => z*w b)
  ((elliptic_form_symmetric_bilinear A).2 _ _)).
Qed.

Lemma giusti_10_3_normal_decomposition second :
  elliptic_symbol_core A second = S (second ord0 ord0) + giusti_10_3_tangential_contribution second.
Proof.
have eCore : elliptic_symbol_core A second =
    \sum_(i < n.+1) \sum_(j < n.+1) B i j (second i j).
  rewrite /elliptic_symbol_core; apply: eq_bigr=> i _.
  by rewrite exchange_big.
rewrite eCore giusti_10_3_normal_symbol /giusti_10_3_tangential_contribution.
by rewrite [in LHS]big_ord_recl [in LHS]big_ord_recl /= addrA.
Qed.

Theorem giusti_10_3_recover_normal_derivative (c M : R) :
  (symmetric_operator_norm (inner_norm_real_norm hH).1
    (fun r : R^o => (`|r|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c ->
  exists inverse : Hom Y Y, cancel S inverse /\ cancel inverse S /\
    forall second load, elliptic_symbol_core A second = load ->
      second ord0 ord0 = inverse (load - giusti_10_3_tangential_contribution second) /\
      NY (second ord0 ord0) <= c^-1 * NY (load - giusti_10_3_tangential_contribution second).
Proof.
move=> hM hc.
have hUnit := @coordinate_basis_inner_norm R n.+1 ord0.
have [_ [_ [inverse [hInverse [hRight hBound]]]]] :=
  @federer_5_2_11_symbol_unit R n.+1 k A M c hM hc (e ord0) hUnit.
exists inverse; split=> //; split=> //.
move=> second load <-.
rewrite giusti_10_3_normal_decomposition addrK hInverse.
split=> //.
by move: (hBound (S (second ord0 ord0))); rewrite hInverse.
Qed.
End BoundaryNormal.
