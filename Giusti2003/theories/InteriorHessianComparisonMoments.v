(** Giusti (2003), section 10.2, (10.38)–(10.39).
    Apply the quadratic inequalities to the full family of
    Hessian columns and keep the comparison constant arbitrary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities Hom
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP EllipticFiniteTestIntegrals.
From Giusti2003 Require Import BoundaryHessianDifferenceMoments BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHessianComparisonMoments.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation HT := (inner_metric_space hH).
Local Notation sq F := (fun x => (inner_norm hH (F x))^+2).
Local Notation full G := (fun x => \sum_(i < m) sq (G i) x).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M F := (is_measure_measurable_function mu (partial_function_total (F : E -> HT))).
Local Notation I f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (P V Z : 'I_m -> E -> H) (L : 'I_m -> H).
Local Notation shift F := (fun i x => F i x-L i).
Local Notation diff F G := (fun i x => F i x-G i x).

Theorem giusti_10_39_shifted_hessian_sum_moment b d :
  (forall i x, P i x=V i x+Z i x) ->
  (forall i, M (P i)) -> (forall i, M (V i)) -> (forall i, M (Z i)) ->
  I (full (shift V)) b -> I (full Z) d ->
  exists a, I (full (shift P)) a /\ a <= 2*(b+d).
Proof.
move=> hE hP hV hZ hb hd.
have [q [hq eq]] := @giusti_10_39_hessian_column_moments R E m k mu hm (shift V) b
  (fun i => @giusti_10_39_shifted_column_measurable R E m k mu hm (V i) (L i) (hV i)) hb.
have [r [hr er]] := @giusti_10_39_hessian_column_moments R E m k mu hm Z d hZ hd.
have hLocal i := @giusti_10_39_shifted_column_comparison R E m k mu hm (P i) (V i) (Z i) (L i) (q i) (r i)
  (hE i) (hP i) (hq i) (hr i).
have [a ha] := choice hLocal.
exists (\sum_i a i); split.
- exact: (@elliptic_finite_test_integrals_sum R E mu hm 'I_m (fun i => sq (shift P i)) a (fun i => (ha i).1)).
rewrite -eq -er -big_split mulr_sumr.
by apply: ler_sum=> i _; exact: (ha i).2.
Qed.

Theorem giusti_10_39_shifted_hessian_difference_moment b d :
  (forall i, M (P i)) -> (forall i, M (Z i)) -> I (full (shift P)) b -> I (full Z) d ->
  exists q : 'I_m -> R,
    (forall i, M (shift (diff P Z) i) /\ I (sq (shift (diff P Z) i)) (q i)) /\
    \sum_i q i <= 2*(b+d).
Proof.
move=> hP hZ hb hd.
have hM i := @giusti_10_39_shifted_column_measurable R E m k mu hm (P i) (L i) (hP i).
have [p [hp _]] := @giusti_10_39_hessian_column_moments R E m k mu hm (shift P) b hM hb.
have [r [hr _]] := @giusti_10_39_hessian_column_moments R E m k mu hm Z d hZ hd.
have [q [hq hQ]] := @giusti_10_38_hessian_difference_moments R E m k mu hm (shift P) Z b d
  (fun i => ex_intro _ (p i) (conj (hM i) (hp i)))
  (fun i => ex_intro _ (r i) (conj (hZ i) (hr i))) hb hd.
exists q; split; last exact hQ.
move=> i.
have e : shift (diff P Z) i = diff (shift P) Z i.
  by apply: funext=> x; rewrite addrAC.
have eS := congr1 (fun f : E -> H => sq f) e.
split.
- by rewrite e; exact: (hq i).1.
by rewrite eS; exact: (hq i).2.
Qed.
End InteriorHessianComparisonMoments.
