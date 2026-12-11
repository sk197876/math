(** Giusti (2003), Theorem 2.10, p. 54.
    A cube average differs from the value at a point by at most the
    integral of the absolute error on a containing ball divided by cube mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureIntegralAbsolute
  MeasureSubsetIntegral MeasureSubsetConstantIntegral PartialFunctionUP
  PartialZeroExtension PartialAbsolutePartsGraph PartialExtendedArithmetic RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderTopology.
From Giusti2003 Require Import CalderonZygmundCellMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanError.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable g : X -> R.
Hypothesis hG : is_measure_summable mu (real_total_integrand g).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation cut := (giusti_calderon_zygmund_cutoff (R:=R) (X:=X)).
Local Notation J A := (giusti_calderon_zygmund_integral mu g A).

Lemma giusti_2_10_cutoff_constant_integral (A : set X) (m c : R) :
  measure_measurable mu A -> mu A = m%:E -> 0 <= c ->
  Int (cut (fun _ => c) A) (c * m).
Proof.
move=> hA hMass hc.
have hcE : (0 <= c%:E)%E by rewrite lee_fin.
have hi := @measure_nonnegative_constant_subset_integral R X mu A c%:E hMu hA hcE.
rewrite hMass -EFinM in hi.
apply: (measure_integral_graph_equivalent _ hi)=> x z.
rewrite partial_function_zero_extension_graph real_total_integrand_graph /cut.
change (((A x /\ c%:E = z) \/ (~ A x /\ z = 0%E)) <->
  ((if pselect (A x) then c else 0)%:E = z)).
case: pselect=> hX.
- split; first by move=> [[_ h]|[h _]].
  by move=> h; left.
split.
- by move=> [[h _]|[_ ->]].
by move=> <-; right.
Qed.

Lemma giusti_2_10_mean_error_bound (A B : set X) (m c b : R) :
  measure_measurable mu A -> A `<=` B -> mu A = m%:E ->
  0 < m -> 0 <= c ->
  is_measure_subset_integral mu B (real_total_integrand (fun y => `|g y-c|)) b%:E ->
  `|giusti_calderon_zygmund_mean mu g A-c| <= b/m.
Proof.
move=> hA hAB hMass hm hc hB.
pose G := cut g A.
pose K := cut (fun _ => c) A.
have hI := @giusti_2_10_cutoff_integral R X mu hMu g hG A hA.
have hK := giusti_2_10_cutoff_constant_integral hA hMass hc.
have hS := @real_total_integral_subtract R X mu hMu G K (J A) (c * m) hI hK.
have [v [hv hLe]] := @measure_integral_absolute_bound R X mu hMu _ _ hS.
have hV : (v <= b%:E)%E.
  apply: (measure_integral_monotone hMu hv hB).
  apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
  have hL : partial_function_graph (partial_extended_function_absolute_value
      (real_total_integrand (fun y => G y-K y))) x (`|G x-K x|)%:E.
    exists (G x-K x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  case: (pselect (A x))=> hX.
  - have hBX := hAB x hX.
    have e : `|G x-K x| = `|g x-c|.
      by rewrite /G /K !giusti_2_10_cutoff_on.
    exists (`|G x-K x|)%:E, (`|g x-c|)%:E; split=> //.
    split; last by rewrite e.
    apply/partial_function_zero_extension_graph; left; split=> //.
    exact/real_total_integrand_graph.
  have e : `|G x-K x| = 0.
    by rewrite /G /K !giusti_2_10_cutoff_off ?subrr ?normr0.
  case: (pselect (B x))=> hBX.
  - exists (`|G x-K x|)%:E, (`|g x-c|)%:E; split=> //.
    split; last by rewrite e lee_fin normr_ge0.
    apply/partial_function_zero_extension_graph; left; split=> //.
    exact/real_total_integrand_graph.
  exists (`|G x-K x|)%:E, 0%E; split=> //.
  split; last by rewrite e.
  by apply/partial_function_zero_extension_graph; right; split.
have hb : `|J A-c * m| <= b.
  rewrite -lee_fin; exact: le_trans hLe hV.
rewrite /giusti_calderon_zygmund_mean hMass /=.
have e : J A/m-c = (J A-c * m)/m by rewrite mulrBl -mulrA divff ?mulr1 ?lt0r_neq0.
have hInv : 0 <= m^-1 by rewrite invr_ge0 ltW.
rewrite e normrM (ger0_norm hInv).
exact: (@ler_wpM2r R m^-1 hInv _ _ hb).
Qed.
End MeanError.
