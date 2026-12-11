(** Giusti (2003), Theorem 10.3, p. 353, and the argument for (10.12).
    Once the right-hand side of the normal equation is square
    integrable, the bound for the inverse normal coefficient gives
    a square integral bound for the normal-normal derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  Hom EuclideanHomInnerCharts HilbertFormCompactness SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticSymbolOperator RealNormUP NormMetric
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  PartialFunctionBasic PartialNormPower PartialExtendedOrderLoci ExtendedRealOrderTopology
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds
  LatticeL1ApproximationLaws MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableNormPower RealPower RealPowerContinuity MeasureIntegralUniqueness.
From Giusti2003 Require Import BoundaryNormalBlock.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalIntegral.
Variables (R : realType) (S : choiceType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Variable mu : set S -> \bar R.
Hypothesis hMu : is_measure mu.
Variable A : S -> S_m H R^o 2.
Variable second : S -> 'I_n.+1 -> 'I_n.+1 -> Y.
Variable load : S -> Y.
Local Notation d2 x := (second x ord0 ord0).
Local Notation rhs x := (load x - giusti_10_3_tangential_contribution (A x) (second x)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_3_normal_square_integral_of_rhs (c b : R) (F0 G0 : S -> Y) :
  measure_almost_everywhere mu [set x | 0 <= c^-1 /\ NY (F0 x) <= c^-1*NY (G0 x)] ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (F0 x : real_norm_metric_space hNY))) ->
  Int (fun x => (NY (G0 x))^+2) b ->
  exists l : R, Int (fun x => (NY (F0 x))^+2) l /\ 0 <= l <= (c^-1)^+2*b.
Proof.
move=> hEq hDer hB.
pose F x := (NY (F0 x))^+2.
pose G x := (c^-1)^+2 * (NY (G0 x))^+2.
have hG : Int G ((c^-1)^+2*b) := real_total_integral_scale hMu _ hB.
have hPower := @measurable_norm_positive_power R S Y NY hNY mu hMu 2 _ (@ltr0n R 2) hDer.
have hF : is_measure_measurable_function mu (real_total_integrand F).
  apply: (@measurable_function_graph_equivalent R S (extended_real_line R) mu _ _ _ hPower)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  change ((exists w : Y, F0 x = w /\ (real_power (NY w) 2)%:E = z) <-> (F x)%:E = z).
  split.
  - by move=> [w [<- hw]]; rewrite /F -real_power_two ?inner_norm_nonnegative.
  move=> hz; exists (F0 x); split=> //.
  by rewrite real_power_two ?inner_norm_nonnegative.
have hDom : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand F) (real_total_integrand G)).
  apply: (@measure_almost_everywhere_mono R S mu hMu _ _ _ hEq)=> x [hC0 hN].
  have hRight : 0 <= c^-1 * NY (G0 x) by rewrite mulr_ge0 ?hC0 ?inner_norm_nonnegative.
  exists (F x)%:E, (G x)%:E; split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin /F /G -exprMn (@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative ?hRight.
have [a [b' [hI [hI' hLe]]]] := @measurable_integral_comparison R S mu hMu
  _ _ hF hG.1 hDom (or_introl (ex_intro _ _ (conj hG (ltry _)))).
have hUp := measure_integral_unique hI' hG.
rewrite hUp in hLe.
have hLo : (0 <= a)%E.
  apply: (@measure_integral_monotone R S mu hMu _ _ _ _ (real_total_zero_integral hMu) hI).
  exact: (@real_total_pointwise_order_almost R S mu hMu _ _ (fun x => sqr_ge0 _)).
have hFin : a \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans hLe (ltry _).
exists (fine a); rewrite fineK //.
by split=> //; rewrite -!lee_fin fineK // hLo hLe.
Qed.


Theorem giusti_10_3_normal_square_integral (c M b : R) :
  measure_almost_everywhere mu [set x |
    (symmetric_operator_norm (inner_norm_real_norm hH).1
      (fun r : R^o => (`|r|)%R) (A x) <= M%:E)%E /\
    is_strong_ellipticity_bound (A x) c /\ elliptic_symbol_core (A x) (second x) = load x] ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (d2 x : real_norm_metric_space hNY))) ->
  Int (fun x => (NY (rhs x))^+2) b ->
  exists l : R, Int (fun x => (NY (d2 x))^+2) l /\ 0 <= l <= (c^-1)^+2*b.
Proof.
move=> hEq hDer hB.
apply: (@giusti_10_3_normal_square_integral_of_rhs c b (fun x => d2 x) (fun x => rhs x) _ hDer hB).
apply: (@measure_almost_everywhere_mono R S mu hMu _ _ _ hEq)=> x [hM [hc hL]].
have [inv [hIL [hIR hNorm]]] := @giusti_10_3_recover_normal_derivative R n k (A x) c M hM hc.
split; last exact: (hNorm (second x) (load x) hL).2.
by rewrite invr_ge0; exact: ltW hc.1.
Qed.
End BoundaryNormalIntegral.
