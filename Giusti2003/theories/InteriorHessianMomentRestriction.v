(** Giusti (2003), section 10.2, (10.38)–(10.39).
    Restrict the sum of the column moments to a smaller ball.
    The same argument applies after subtracting a constant Hessian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities Hom
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP EllipticFiniteTestIntegrals.
From Giusti2003 Require Import BoundarySquareRestriction BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHessianMomentRestriction.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation HT := (inner_metric_space hH).
Local Notation sq F := (fun x => (inner_norm hH (F x))^+2).
Local Notation full G := (fun x => \sum_(i < m) sq (G i) x).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variables U V : set E.
Hypotheses (hVU : V `<=` U) (hV : measure_measurable mu V).
Local Notation mu0 W := (measure_restrict mu W).
Local Notation hm0 W := (measure_restrict_is_measure hm W).
Local Notation M W F := (is_measure_measurable_function (mu0 W) (partial_function_total (F : E -> HT))).
Local Notation I W f b := (is_measure_integral (mu0 W) (real_total_integrand f) b%:E).

Theorem giusti_10_38_hessian_moment_restrict (G : 'I_m -> E -> H) b :
  (forall i, M U (G i)) -> I U (full G) b ->
  exists q : 'I_m -> R, (forall i, M V (G i) /\ I V (sq (G i)) (q i)) /\
    I V (full G) (\sum_i q i) /\ \sum_i q i <= b.
Proof.
move=> hG hb.
have [a [ha ea]] := @giusti_10_39_hessian_column_moments R E m k (mu0 U) (hm0 U) G b hG hb.
have hA i : exists q, (M V (G i) /\ I V (sq (G i)) q) /\ q <= a i.
  have [hM [q [hq hQ]]] := @giusti_10_3_square_moment_restrict R E H dotH hH mu hm U V hVU hV
    (G i) (a i) (hG i) (ha i).
  by exists q.
have [q hQ] := choice hA.
exists q; split; first by move=> i; exact: (hQ i).1.
split.
- exact: (@elliptic_finite_test_integrals_sum R E (mu0 V) (hm0 V) 'I_m (fun i => sq (G i)) q
    (fun i => (hQ i).1.2)).
rewrite -ea.
by apply: ler_sum=> i _; exact: (hQ i).2.
Qed.
End InteriorHessianMomentRestriction.
