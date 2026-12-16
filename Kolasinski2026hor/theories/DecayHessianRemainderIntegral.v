(** Kolasiński, Lemma 9.19, eq:decay:remainders. The bound for
    the Hessian error at the comparison gradient gives half the
    Hessian Lipschitz bound times the squared gradient integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticEnergyComparison EuclideanLebesgueDimensions MeasureUP
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHessianRemainderIntegral.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation H := (Hom (E k) (E l)).
Local Notation IP := (@euclidean_hom_inner_productP R k l).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation B := (S_m H R^o 2).
Local Notation onorm := (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variables (U : set X) (A : X -> B) (D Z : X -> H).

Theorem mk2_9_19_remainder_test_integral (L e E2 : R) :
  0 <= L -> (forall x, U x -> N (Z x) <= 1) ->
  (forall x, U x -> (onorm (A x) <= (L/2*N (D x))%:E)%E) ->
  is_elliptic_gradient_square U D E2 -> is_elliptic_energy U A Z D e ->
  `|e| <= L/2*E2.
Proof.
move=> L0 unit remainder square action.
have measure_Leb := euclidean_lebesgue_is_measure R k.
pose F x := elliptic_form_value (A x) (Z x) (D x).
pose F0 x := if pselect (U x) then F x else 0.
pose S0 x := if pselect (U x) then (N (D x))^+2 else 0.
have full_action : is_measure_integral Leb (real_total_integrand F0) e%:E.
  apply: (@real_subset_integral_total R X Leb U F F0 e%:E _ _).1 action;
    by move=> x hx; rewrite /F0; case: pselect.
have full_square : is_measure_integral Leb (real_total_integrand S0) E2%:E.
  apply: (@real_subset_integral_total R X Leb U (fun x => (N (D x))^+2) S0 E2%:E _ _).1 square;
    by move=> x hx; rewrite /S0; case: pselect.
have majorant := @real_total_integral_scale R X Leb measure_Leb _ _ (L/2) full_square.
have bound x : `|F0 x| <= L/2*S0 x.
  rewrite /F0 /S0; case: pselect=> hx; last by rewrite normr0 mulr0.
  have nx := inner_norm_nonnegative IP (D x).
  have product0 : 0 <= L/2*N (D x) := mulr_ge0 (divr_ge0 L0 (ler0n R 2)) nx.
  have size := @elliptic_form_value_bound R H N hN (A x) _ (remainder x hx) (Z x) (D x).
  have h := @ler_wpM2l R (L/2*N (D x)) product0 _ _ (unit x hx).
  rewrite mulr1 in h.
  have comparison := le_trans size (@ler_wpM2r R (N (D x)) nx _ _ h).
  have regroup : (L/2*N (D x))*N (D x) = L/2*(N (D x))^+2 by rewrite expr2 mulrA.
  by rewrite regroup in comparison.
have [a [I_a abs_a]] := real_total_dominated_integral measure_Leb full_action.1 majorant bound.
by rewrite (EFin_inj (measure_integral_unique full_action I_a)).
Qed.

End DecayHessianRemainderIntegral.
