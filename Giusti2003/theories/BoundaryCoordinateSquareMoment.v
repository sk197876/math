(** Giusti (2003), section 8.5 and Theorem 10.3. Assemble the
    square norm of a Euclidean weak gradient from its scalar
    component moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerProductUP
  MeasureUP MeasureIntegralUP EllipticFiniteTestIntegrals
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SummableRealFunctionUP.
From Giusti2003 Require Import BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCoordinateSquareMoment.
Variables (R : realType) (E : choiceType) (m : nat).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable w : 'I_m -> E -> R.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem giusti_10_3_coordinate_square_moment (a : 'I_m -> R) :
  (forall j, I (fun x => (w j x)^+2) (a j)) ->
  I (fun x => (NX ([ffun j => w j x] : X))^+2) (\sum_j a j).
Proof.
move=> hW.
have h := @elliptic_finite_test_integrals_sum R E mu hm 'I_m
  (fun j x => (w j x)^+2) a hW.
have eF : (fun x => (NX ([ffun j => w j x] : X))^+2) = fun x => \sum_j (w j x)^+2.
  apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> j _; rewrite ffunE expr2.
by rewrite eF.
Qed.

Corollary giusti_10_3_coordinate_lp_square_moment :
  (forall j, total_scalar_lp mu (2:R)%:E (w j)) ->
  I (fun x => (NX ([ffun j => w j x] : X))^+2)
    (\sum_j (finite_total_scalar_lp_norm mu (2:R)%:E (w j))^+2).
Proof.
move=> hW; apply: giusti_10_3_coordinate_square_moment=> j.
exact: (@giusti_10_3_scalar_lp_quadratic_moment R E mu hm (w j) (hW j)).1.
Qed.
End BoundaryCoordinateSquareMoment.
