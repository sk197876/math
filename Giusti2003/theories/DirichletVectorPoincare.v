(** Giusti (2003), §10.4, p. 370, (10.62).
    Apply the scalar zero-trace Poincaré inequality to each
    coordinate of the solution and sum the squared integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanHomInnerCharts HomInnerCoordinates FiniteCoordinates EuclideanStiefelInnerSplitting
  MeasureUP MeasureIntegralUP SummableRealFunctionUP EllipticFiniteTestIntegrals
  RealTotalCharacteristicBounds RadialHolderExtensionPolar.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVectorPoincare.
Variables (R : realType) (S : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).
Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (u : S -> Y) (Du : S -> H).
Local Notation row x j := ([ffun i : 'I_m => Du x (e i) j] : X).

Local Lemma giusti_10_62_euclidean_value_squares x :
  (NY (u x))^+2 = \sum_(j < k) (u x j)^+2.
Proof.
rewrite inner_norm_sqr /euclidean_inner_product.
by apply: eq_bigr=> i _; rewrite expr2.
Qed.

Local Lemma giusti_10_62_euclidean_gradient_squares x :
  (NH (Du x))^+2 = \sum_(j < k) (NX (row x j))^+2.
Proof.
rewrite inner_norm_sqr /euclidean_hom_inner_product
  (@hom_inner_orthonormal_sum R X Y _ _ hX hY m e (@coordinate_basisP R m)
    m e (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)).
transitivity (\sum_(i < m) \sum_(j < k) (Du x (e i) j)^+2).
- apply: eq_bigr=> i _.
  rewrite /euclidean_inner_product; by apply: eq_bigr=> j _; rewrite expr2.
rewrite exchange_big; apply: eq_bigr=> j _.
rewrite inner_norm_sqr /euclidean_inner_product.
by apply: eq_bigr=> i _; rewrite !ffunE expr2.
Qed.

Theorem giusti_10_62_vector_poincare_from_coordinates (rho : R) (a b : 'I_k -> R) :
  0 <= rho ->
  (forall j, Int (fun x => (u x j)^+2) (a j)) ->
  (forall j, Int (fun x => (NX (row x j))^+2) (b j)) ->
  (forall j, Num.sqrt (a j) <= rho*Num.sqrt (b j)) ->
  Int (fun x => (NY (u x))^+2) (\sum_j a j) /\
  Int (fun x => (NH (Du x))^+2) (\sum_j b j) /\
  Num.sqrt (\sum_j a j) <= rho*Num.sqrt (\sum_j b j).
Proof.
move=> hRho hA hB hP.
have eA : (fun x => (NY (u x))^+2) = fun x => \sum_j (u x j)^+2.
  by apply: funext=> x; rewrite giusti_10_62_euclidean_value_squares.
have eB : (fun x => (NH (Du x))^+2) = fun x => \sum_j (NX (row x j))^+2.
  by apply: funext=> x; rewrite giusti_10_62_euclidean_gradient_squares.
split.
- rewrite eA; exact: (@elliptic_finite_test_integrals_sum R S mu hm [the finType of 'I_k] _ _ hA).
split.
- rewrite eB; exact: (@elliptic_finite_test_integrals_sum R S mu hm [the finType of 'I_k] _ _ hB).
have ha j : 0 <= a j.
  have h := @total_integral_nonnegative R S mu _ (a j)%:E hm
    (fun x => sqr_ge0 (u x j)) (hA j).
  by rewrite lee_fin in h.
have hb j : 0 <= b j.
  have h := @total_integral_nonnegative R S mu _ (b j)%:E hm
    (fun x => sqr_ge0 (NX (row x j))) (hB j).
  by rewrite lee_fin in h.
have haS : 0 <= \sum_j a j by apply: sumr_ge0.
have hbS : 0 <= \sum_j b j by apply: sumr_ge0.
have hRight : 0 <= rho*Num.sqrt (\sum_j b j) by rewrite mulr_ge0 ?sqrtr_ge0.
rewrite -(ler_sqr (sqrtr_ge0 _) hRight) exprMn !sqr_sqrtr // mulr_sumr.
apply: ler_sum=> j _.
have hR : 0 <= rho*Num.sqrt (b j) by rewrite mulr_ge0 ?sqrtr_ge0.
move: (hP j); by rewrite -(ler_sqr (sqrtr_ge0 _) hR) exprMn !sqr_sqrtr.
Qed.
End DirichletVectorPoincare.
