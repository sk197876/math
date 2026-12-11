(** Giusti (2003), Lemma 2.3, p. 59.
    The initial Chebyshev bound for a strict superlevel inside the
    cube uses the actual finite integral of its length field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureSubsetIntegral MeasureSubsetConstantIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension RealSubsetIntegralGraph
  SummableRealFunctionUP RealMetricBackground RealTotalMeasurabilityProjection
  MeasurableTotalBasic ScalarRemainderMeasurability ExtendedRealOrderTopology.
From Giusti2003 Require Import CalderonZygmundCellMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellMarkov.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable domain : set X.
Variable g : X -> R.

Theorem giusti_2_3_cell_chebyshev (J sigma : R) :
  0 < sigma -> (forall x, domain x -> 0 <= g x) ->
  is_measure_subset_integral mu domain (real_total_integrand g) J%:E ->
  (mu [set x | domain x /\ (sigma < g x)%R] <= (J/sigma)%:E)%E.
Proof.
move=> hs hg hJ.
pose f := giusti_calderon_zygmund_cutoff g domain.
have hI := (@real_subset_integral_total R X mu domain g f J%:E
  (fun x => @giusti_2_10_cutoff_on R X g domain x)
  (fun x => @giusti_2_10_cutoff_off R X g domain x)).1 hJ.
have hF := @real_total_measurability_projection R X mu hMu f hI.1.
pose L := [set x | domain x /\ (sigma < g x)%R].
have hEq : L = [set x | sigma < f x].
  apply/seteqP; split=> x.
  - move=> [hx hg']; change (is_true ((sigma < f x)%R)).
    by rewrite /f (@giusti_2_10_cutoff_on R X g domain x hx).
  change (is_true ((sigma < f x)%R) -> domain x /\ (sigma < g x)%R).
  case: (pselect (domain x))=> hx.
  - by rewrite /f (@giusti_2_10_cutoff_on R X g domain x hx); split.
  by rewrite /f (@giusti_2_10_cutoff_off R X g domain x hx) ltNge (ltW hs).
have hL : measure_measurable mu L.
  rewrite hEq.
  exact: (measurable_total_real_strict_comparison hMu
    (@measurable_total_constant R X (real_line_metric R) mu hMu sigma) hF).
have hsE : (0 <= sigma%:E)%E by rewrite lee_fin ltW.
have hS := @measure_nonnegative_constant_subset_integral R X mu L sigma%:E hMu hL hsE.
have hCmp : (sigma%:E*mu L <= J%:E)%E.
  apply: (measure_integral_monotone hMu hS hI).
  apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
  have hVal : partial_function_graph (real_total_integrand f) x (f x)%:E.
    exact/real_total_integrand_graph.
  case: (pselect (L x))=> hx.
  - exists sigma%:E, (f x)%:E; split.
    + by apply/partial_function_zero_extension_graph; left; split.
    split=> //; rewrite lee_fin.
    apply: ltW; by move: hx; rewrite hEq.
  exists 0%E, (f x)%:E; split.
  - by apply/partial_function_zero_extension_graph; right; split.
  split=> //; rewrite lee_fin.
  case: (pselect (domain x))=> hX.
  - by rewrite /f giusti_2_10_cutoff_on //; exact: hg.
  by rewrite /f giusti_2_10_cutoff_off.
have hInv : (0 <= (sigma^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
have h := lee_wpmul2l hInv hCmp.
rewrite muleA -!EFinM mulVf ?mul1e ?lt0r_neq0 // in h.
by rewrite mulrC in h.
Qed.
End CellMarkov.
