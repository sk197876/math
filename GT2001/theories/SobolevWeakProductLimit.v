(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151.
    Prove closure through bounded multiplier approximation using the
    original signed tests and Theorem 7.4. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureAlmostUP MeasurableFunctionUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpNormLaws
  TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  ExtendedRealOrderLimit RealErrorOrderLimit RealFiniteOrderLimitSum.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevLocalIntegrability SobolevLpWeakClosure.
From GT2001 Require Import SobolevMultiplierLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakCoefficientLimit.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation SS := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation M f := (@is_measure_measurable_function R T [the topologicalType of SS] mu (total_scalar_function f)).
Local Notation Lim z := (extended_order_limit (fun n => (z n)%:E) 0).
Variable i : 'I_m.
Local Notation Weak := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Variables (u w a b : X -> R) (aj bj : nat -> X -> R).
Local Notation value c := (fun x : X => c x*u x).
Local Notation derivative c d := (fun x : X => c x*w x+d x*u x).
Local Notation conv c d := (measure_almost_everywhere mu
  [set x : T | (fun n => (c n x : SS)) @ \oo --> (d x : SS)]).

Theorem gt_7_18_weak_coefficient_product_of_bounded_approximation (B C : R) :
  0 <= B -> 0 <= C -> L u -> L w ->
  (forall n, M (aj n) /\ M (bj n) /\ L (value (aj n)) /\
    L (derivative (aj n) (bj n)) /\ Weak (value (aj n)) (derivative (aj n) (bj n))) ->
  M a -> M b -> (forall n x, `|aj n x| <= B) -> (forall x, `|a x| <= B) ->
  (forall n x, `|bj n x| <= C) -> (forall x, `|b x| <= C) ->
  conv aj a -> conv bj b ->
  L (value a) /\ L (derivative a b) /\ Weak (value a) (derivative a b).
Proof.
move=> hB hC hu hw hApprox ha hb hAj hA hBj hBnd hConvA hConvB.
have hMeasA n := (hApprox n).1.
have hMeasB n := (hApprox n).2.1.
pose eU n x := (aj n x-a x)*u x.
pose eW n x := (aj n x-a x)*w x.
pose eB n x := (bj n x-b x)*u x.
have [hEU hLU] := @gt_7_18_bounded_coefficient_product_limit R T mu hMu p (ltW hp)
  aj a u B hB hMeasA ha hu hAj hA hConvA.
have [hEW hLW] := @gt_7_18_bounded_coefficient_product_limit R T mu hMu p (ltW hp)
  aj a w B hB hMeasA ha hw hAj hA hConvA.
have [hEB hLB] := @gt_7_18_bounded_coefficient_product_limit R T mu hMu p (ltW hp)
  bj b u C hC hMeasB hb hu hBj hBnd hConvB.
pose e n x := eW n x+eB n x.
have hE n : L (e n) := @total_scalar_lp_add R T mu hMu p%:E _ _ (hEW n) (hEB n).
have eVal n : (fun x => value (aj n) x-value a x) = eU n.
  by apply: funext=> x; rewrite /eU mulrBl.
have eDer n : (fun x => derivative (aj n) (bj n) x-derivative a b x) = e n.
  by apply: funext=> x; rewrite /e /eW /eB; ring.
have eA : value a = (fun x => value (aj 0%N) x-eU 0%N x).
  by rewrite -eVal; apply: funext=> x; ring.
have eB0 : derivative a b = (fun x => derivative (aj 0%N) (bj 0%N) x-e 0%N x).
  by rewrite -eDer; apply: funext=> x; ring.
have huA : L (value a).
  rewrite eA; exact: (@total_scalar_lp_subtract R T mu hMu p%:E _ _ (hApprox 0%N).2.2.1 (hEU 0%N)).
have hwA : L (derivative a b).
  rewrite eB0; exact: (@total_scalar_lp_subtract R T mu hMu p%:E _ _ (hApprox 0%N).2.2.2.1 (hE 0%N)).
have hT : Lim (fun n => N (e n)).
  apply: (@real_integral_error_comparison_limit R _ (fun n => N (eW n)+N (eB n)) 0).
  - move=> n; rewrite subr0.
    have hN0 : 0 <= N (e n).
      have hh := @total_scalar_lp_norm_nonnegative R T mu hMu p%:E _ (hE n).1 (hE n).2.1.
      by rewrite -(@finite_total_scalar_lp_norm_exact R T mu hMu p%:E _ (hE n)) lee_fin in hh.
    rewrite (ger0_norm hN0).
    exact: (function_seminorm_triangle (@finite_total_scalar_lp_norm_laws R T mu hMu p%:E)
      (hEW n) (hEB n)).
  by have hSum := @real_finite_order_limit_sum R _ _ 0 0 hLW hLB; rewrite addr0 in hSum.
split=> //; split=> //.
apply: (@gt_7_4_weak_derivative_of_local_lone_limit R m U hU 1%N (gt_one_coordinate_multiindex i)
  (value a) (derivative a b) (fun n => value (aj n)) (fun n => derivative (aj n) (bj n))).
- exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hMass0 hMass huA).
- exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hMass0 hMass hwA).
- apply: (@gt_7_4_finite_lp_local_lone_limit R m U p mass hp hMass0 hMass).
  - by move=> n; rewrite eVal; exact: hEU.
  have eN : (fun n => (N (fun x => value (aj n) x-value a x))%:E) =
      fun n => (N (eU n))%:E by apply: funext=> n; rewrite eVal.
  by rewrite eN.
- apply: (@gt_7_4_finite_lp_local_lone_limit R m U p mass hp hMass0 hMass).
  - by move=> n; rewrite eDer; exact: hE.
  have eN : (fun n => (N (fun x => derivative (aj n) (bj n) x-derivative a b x))%:E) =
      fun n => (N (e n))%:E by apply: funext=> n; rewrite eDer.
  by rewrite eN.
by move=> n; exact: (hApprox n).2.2.2.2.
Qed.
End WeakCoefficientLimit.
