(** MK2, Lemma 6.11, p. 18, (4). A volume load acts
    boundedly on zero-trace tests equipped with the conjugate
    gradient norm. The coordinate bound combines Hölder with
    Poincare's estimate of the values of the tests. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerNormInequalities HilbertFormCompactness
  FiniteCoordinates CoordinateProjection SphereIntegralParametric InnerProductUP EuclideanHomInnerCharts
  MeasureUP MeasureIntegralUP SummableRealFunctionUP EllipticFiniteTestIntegrals
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarFinitePairing ConjugateExponents FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevGradientLength.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumePairing.
Variables (R : realType) (E : choiceType) (k : nat).
Local Notation Y := (R_n R k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation dot := (@euclidean_inner_product R k).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation q := (finite_conjugate_exponent p).
Local Notation L t := (total_scalar_lp mu t%:E).
Local Notation N t := (finite_total_scalar_lp_norm mu t%:E).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem mk2_6_11_volume_test_holder (f theta : E -> Y) C :
  0 <= C -> (forall j, L p (fun x => f x j)) ->
  (forall j, L q (fun x => theta x j) /\ N q (fun x => theta x j) <= C) ->
  exists c : R, Int (fun x => dot (f x) (theta x)) c /\
    `|c| <= k%:R*N p (fun x => NY (f x))*C.
Proof.
move=> hC hf ht.
have hL := @gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp) f hf.
have hCoord j x : `|f x j| <= NY (f x).
  have h := @inner_cauchy R Y dot hY (f x) (@coordinate_basis R k j).
  by rewrite euclidean_inner_basis coordinate_basis_inner_norm mulr1 in h.
have hNF j : N p (fun x => f x j) <= N p (fun x => NY (f x)).
  apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ (hf j) hL)=> x.
  by rewrite (ger0_norm (inner_norm_nonnegative hY _)); exact: hCoord j x.
have hh j := @total_scalar_pairing_finite_exponents R E mu hm p q _ _
  (finite_conjugate_exponent_reciprocals hp) (hf j) (ht j).1.
have [c hc] := choice hh.
exists (\sum_(j < k) c j); split.
- exact: (@elliptic_finite_test_integrals_sum R E mu hm [the finType of 'I_k] _ c (fun j => (hc j).1)).
apply: le_trans (ler_norm_sum _ _ _) _.
have eC : (\sum_(j < k) (N p (fun x => NY (f x))*C)) = k%:R*N p (fun x => NY (f x))*C.
  by rewrite sumr_const card_ord -[RHS]mulrA mulr_natl.
rewrite -eC.
apply: ler_sum=> j _.
apply: le_trans (hc j).2 _.
have h0 : 0 <= N q (fun x => theta x j).
  exact: (@function_seminorm_nonnegative R E (L q) (N q)
    (@finite_total_scalar_lp_norm_laws R E mu hm q%:E) _ (ht j).1).
apply: le_trans (ler_wpM2r h0 (hNF j)) _.
apply: (@ler_wpM2l R (N p (fun x => NY (f x))) _ _ _ (ht j).2).
exact: (@function_seminorm_nonnegative R E (L p) (N p)
  (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ hL).
Qed.
End DirichletVolumePairing.
