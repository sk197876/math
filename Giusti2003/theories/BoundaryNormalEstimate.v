(** Giusti (2003), Theorem 10.3, p. 353, (10.12).
    Apply the inverse of A_nn to the right-hand side of
    (10.10) after subtracting the terms with tangential indices. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates SphereIntegralParametric EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP NormMetric
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP PartialFunctionBasic
  MeasureIntegralUP SummableRealFunctionUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticSymbolOperator.
From Giusti2003 Require Import BoundaryNormalBlock BoundaryNormalSquareIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalEstimate.
Variables (R : realType) (S : choiceType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation e := (@coordinate_basis R n.+1 ord0).
Local Notation norm := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : S -> S_m H R^o 2.
Variable W : 'I_n.+1 -> 'I_n.+1 -> S -> Y.
Variable load : S -> Y.
Local Notation a x i j l b := (elliptic_coefficient (A x) i j l b).
Local Notation term x i j l b := (a x i j l b * W i l x b).
Local Notation d2 x := (W ord0 ord0 x).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Definition giusti_10_3_normal_equation_rhs (x : S) : Y :=
  [ffun j => load x j -
    ((\sum_(l < n) \sum_(b < k) term x ord0 j (lift ord0 l) b) +
     (\sum_(i < n) \sum_(l < n.+1) \sum_(b < k) term x (lift ord0 i) j l b))].

Theorem giusti_10_3_normal_estimate_of_coordinate_equation (c M beta : R) :
  measure_almost_everywhere mu
    [set x | (norm (A x) <= M%:E)%E /\ is_strong_ellipticity_bound (A x) c /\
      forall j, (\sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k) term x i j l b) = load x j] ->
  is_measure_measurable_function mu (partial_function_total (fun x => (d2 x : real_norm_metric_space GY))) ->
  Int (fun x => (NY (giusti_10_3_normal_equation_rhs x))^+2) beta ->
  exists s, Int (fun x => (NY (d2 x))^+2) s /\ 0 <= s <= (c^-1)^+2*beta.
Proof.
move=> hA hMeas hMom.
apply: (@giusti_10_3_normal_square_integral_of_rhs R S k mu hm c beta
  (W ord0 ord0) giusti_10_3_normal_equation_rhs _ hMeas hMom).
apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hA)=> x [hM [hc hEq]].
have hNormal : elliptic_symbol (A x) e (d2 x) = giusti_10_3_normal_equation_rhs x.
  apply/ffunP=> j.
  rewrite giusti_10_3_normal_symbol_coordinates /giusti_10_3_normal_equation_rhs ffunE.
  have hj := hEq j.
  rewrite big_ord_recl in hj.
  rewrite big_ord_recl /= -addrA in hj.
  by rewrite -hj addrK.
have [_ [_ [J [hJ [_ hNorm]]]]] :=
  @federer_5_2_11_symbol_unit R n.+1 k (A x) M c hM hc e (@coordinate_basis_inner_norm R n.+1 ord0).
split; first by rewrite invr_ge0; exact: ltW hc.1.
by move: (hNorm (elliptic_symbol (A x) e (d2 x))); rewrite hJ hNormal.
Qed.
End BoundaryNormalEstimate.
