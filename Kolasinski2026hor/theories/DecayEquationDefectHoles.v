(** Kolasiński, Lemma 9.19, eq:off-X-terms. Estimate the two
    actions over the omitted base using the uniform Hessian bound
    and the Hilbert norms of the two gradients. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EuclideanLebesgueDimensions MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  SubsetAbsoluteIntegral SubsetIntegralUpperConstant PartialFunctionUP PartialAbsolutePartsGraph
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayEquationDefectHoles.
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
Local Notation sqrtk := (Num.sqrt (k%:R : R)).
Variables (O : set X) (A : X -> B) (Dg Du Z : X -> H) (dG : H -> Hom H R^o).
Local Notation first x := (elliptic_form_value (A x) (Z x) (Dg x-Du x)).
Local Notation second x := (dG (Du x) (Z x)).

Theorem mk2_9_19_omitted_base_actions (a b mass : R) :
  (0 < k)%N -> measure_measurable Leb O -> Leb O = mass%:E ->
  (forall x, O x -> N (Z x) <= 1) ->
  (forall x, O x -> N (Dg x) <= sqrtk /\ N (Du x) <= sqrtk) ->
  (forall x, O x -> (onorm (A x) <= 2)%E) ->
  (forall x, O x -> forall v, `|dG (Du x) v| <= 2*N (Du x)*N v) ->
  is_elliptic_energy O A Z (fun x => Dg x-Du x) a ->
  is_measure_subset_integral Leb O (real_total_integrand (fun x => second x)) b%:E ->
  `|a| + `|b| <= 6*sqrtk*mass.
Proof.
move=> dim measured mass_E unit norms Hess flux I_first I_second.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have root_pos : 0 < sqrtk by rewrite sqrtr_gt0 ltr0n.
have root0 := ltW root_pos.
have bound_first x : O x -> `|first x| <= 4*sqrtk.
  move=> Ox.
  have size := @elliptic_form_value_bound R H N hN (A x) 2 (Hess x Ox) (Z x) (Dg x-Du x).
  have len := inner_norm_triangle IP (Dg x) (-Du x).
  rewrite inner_normN in len.
  have [g_bound u_bound] := norms x Ox.
  have diff_bound := le_trans len (lerD g_bound u_bound).
  have test_bound := @ler_wpM2l R 2 (ler0n R 2) _ _ (unit x Ox).
  rewrite mulr1 in test_bound.
  have intermediate := le_trans size (@ler_wpM2r R (N (Dg x-Du x)) (inner_norm_nonnegative _ _) _ _ test_bound).
  have estimate := le_trans intermediate (@ler_wpM2l R 2 (ler0n R 2) _ _ diff_bound).
  have regroup : 2*(sqrtk+sqrtk) = 4*sqrtk by ring.
  by rewrite regroup in estimate.
have bound_second x : O x -> `|second x| <= 2*sqrtk.
  move=> Ox.
  have bound := @ler_wpM2l R (2*N (Du x)) (mulr_ge0 (ler0n R 2) (inner_norm_nonnegative _ _)) _ _ (unit x Ox).
  rewrite mulr1 in bound.
  exact: le_trans (flux x Ox (Z x)) (le_trans bound (@ler_wpM2l R 2 (ler0n R 2) _ _ (norms x Ox).2)).
have tested (f : X -> R) v c : 0 < c -> (forall x, O x -> `|f x| <= c) ->
    is_measure_subset_integral Leb O (real_total_integrand f) v%:E -> `|v| <= c*mass.
  move=> c0 bound I_f.
  have [j [I_abs order]] := subset_integral_absolute_bound measure_Leb I_f.
  have abs_bound x z : O x -> partial_function_graph (partial_extended_function_absolute_value
      (real_total_integrand f)) x z -> (z <= c%:E)%E.
    move=> Ox [w [/real_total_integrand_graph <- <-]].
    by rewrite abse_EFin lee_fin; exact: bound.
  have upper := @subset_integral_positive_constant_upper_bound R X Leb measure_Leb O _ j c measured c0 abs_bound I_abs.
  have comparison := le_trans order upper.
  by rewrite mass_E -EFinM lee_fin in comparison.
have first_bound := tested (fun x => first x) a _ (mulr_gt0 (ltr0n R 4) root_pos) bound_first I_first.
have second_bound := tested (fun x => second x) b _ (mulr_gt0 (ltr0n R 2) root_pos) bound_second I_second.
have estimate := lerD first_bound second_bound.
have regroup : 4*sqrtk*mass+2*sqrtk*mass = 6*sqrtk*mass by ring.
by rewrite regroup in estimate.
Qed.

End DecayEquationDefectHoles.
