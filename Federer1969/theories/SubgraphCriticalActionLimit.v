(** Federer (1969), 4.5.15, p. 511. Bounded truncations
    of the represented log-log example converge in the
    original current test actions by 2.4.9, p. 85. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP RealFunctionalNormUP ExteriorGrading AlternatingPairing PairingLinear CurrentCoefficientNorms
  CurrentDualNorm CurrentMassTestBound CurrentSpaces NormalTopCoefficient
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness MeasureBoundedConvergence PartialExtendedOrderLoci PartialAbsolutePartsGraph
  PartialDominatedConvergence PartialFunctionUP SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalActionLimit.
Variables (R : realType) (h2 : (1+1 : R) != 0) (n m : nat).
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation NY := (@current_form_comass R h2 n m).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation D := (@current_test_space R h2 n setT hU m).
Local Notation ev := (@current_test_value R h2 n setT hU m).

(** Source for [subgraph_critical_density_action_limit]: passage
    from radial truncations to the weak action in Federer 4.5.15,
    p. 511, using dominated convergence, 2.4.9, p. 85, and the
    mass-comass inequality of 1.8.1, p. 38. *)
Lemma subgraph_critical_density_action_limit (xi : nat -> X -> V) (eta : X -> V)
    (H : X -> R) (phi : D) (a : nat -> R) (b : R) :
  is_measure_summable mu (real_total_integrand H) ->
  (forall j, measure_almost_everywhere mu [set x | VN (xi j x) <= H x]) ->
  measure_almost_everywhere mu [set x | exists N : nat, forall j, (N <= j)%N -> xi j x = eta x] ->
  (forall j, is_measure_integral mu (real_total_integrand (fun x => pairing (xi j x) (ev phi x))) (a j)%:E) ->
  is_measure_integral mu (real_total_integrand (fun x => pairing (eta x) (ev phi x))) b%:E ->
  extended_order_limit (fun j => (a j)%:E) b%:E.
Proof.
move=> [z hz] hH hEventually hA hB.
have [c [hc hC]] := @current_test_positive_comass_bound R h2 n m setT hU phi.
pose f j x := pairing (xi j x) (ev phi x).
pose g x := pairing (eta x) (ev phi x).
pose K x := c*H x.
have hK : is_measure_summable mu (real_total_integrand K).
  by exists (c*z); exact: (@real_total_integral_scale R X mu hm H z c hz).
have hBound j : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (f j)))
    (real_total_integrand K)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (hH j))=> x hx.
  have hb := real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n m (xi j x)) (ev phi x).
  rewrite pairing_rightE in hb.
  have h1 := ler_wpM2l (real_seminorm_nonnegative hVN.1 (xi j x)) (hC x Logic.I).
  have h2' := ler_wpM2r (ltW hc) (hx : VN (xi j x) <= H x).
  have hF : `|f j x| <= K x.
    by rewrite /K mulrC; exact: (le_trans hb (le_trans h1 h2')).
  exists (`|f j x|)%:E, (K x)%:E; split.
  - exists (f j x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first exact/real_total_integrand_graph. by rewrite lee_fin.
have hConv : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun j => real_total_integrand (f j)) (real_total_integrand g)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hEventually)=> x [N hN].
  exists (fun j => (f j x)%:E), (g x)%:E; split.
  - by move=> i; exact/real_total_integrand_graph.
  - split; first exact/real_total_integrand_graph.
    split=> p hp; exists N=> j hj; by rewrite /f /g (hN j hj).
have [a' [e [b' [hA' [hB' [_ [_ hLim]]]]]]] :=
  @measure_bounded_convergence R X mu hm (fun j => real_total_integrand (f j))
    (real_total_integrand g) (real_total_integrand K) hK
    (fun j => (hA j).1) hB.1 hBound hConv.
have ea : a' = a.
  by apply: funext=> j; exact: (EFin_inj (measure_integral_unique (hA' j) (hA j))).
have eb := EFin_inj (measure_integral_unique hB' hB).
by rewrite ea eb in hLim.
Qed.
End SubgraphCriticalActionLimit.
