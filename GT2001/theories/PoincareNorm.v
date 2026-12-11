(** Gilbarg and Trudinger (2001), (7.44), p. 164.
    Take the p-th root and pass the estimate through Lp approximation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  RealNormUP NormMetric MeasurableFunctionUP SummableRealFunctionUP RealTotalCharacteristicBounds
  MeasureNonnegativeIntegral RealPower RealPowerContinuity FunctionLatticeSeminormUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpLattice.
From GT2001 Require Import PotentialLpHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PoincareNorm.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation hL := (@finite_total_scalar_lp_norm_laws R X mu hm p%:E).
Local Notation Meas f := (@is_measure_measurable_function R X
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu
  (total_scalar_function f)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation pow t := (real_power `|t| p).

Lemma gt_7_44_norm_of_power_bound (rho : R) (u f : X -> R) (a b : R) :
  0 <= rho -> Meas u -> Meas f ->
  Int (fun x => pow (f x)) a -> Int (fun x => pow (u x)) b ->
  b <= real_power rho p * a ->
  L u /\ L f /\ N u <= rho * N f.
Proof.
move=> hR hu hf ha hb hBound.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
have hpInv : 0 < p^-1 by rewrite invr_gt0.
have hNonneg (g : X -> R) c : Int (fun x => pow (g x)) c -> 0 <= c.
  move=> hg.
  have hPos := @real_total_nonnegative_almost R X mu hm (fun x => pow (g x))
    (fun _ => real_power_nonnegative _ _).
  have [hI hI0] := @nonnegative_measurable_function_integral R X mu hm _ hg.1 hPos.
  by move: hI0; rewrite (measure_integral_unique hI hg) lee_fin.
have ha0 := hNonneg _ _ ha.
have hb0 := hNonneg _ _ hb.
have [hF hNF] := @gt_scalar_lp_of_power R X mu hm p f a hp ha0 hf ha.
have [hU hNU] := @gt_scalar_lp_of_power R X mu hm p u b hp hb0 hu hb.
split=> //; split=> //.
rewrite hNU hNF.
have h := real_power_monotone hb0 hBound hpInv.
by rewrite real_power_product ?real_power_nonnegative //
  real_power_root_cancel in h.
Qed.

(** The zero-trace passage, once the test norms converge.
    The approximating load f' is the length of the test gradient. *)
Lemma gt_7_44_norm_of_test_approximation (rho : R) (u f : X -> R) :
  0 <= rho -> L u -> L f ->
  (forall e : R, 0 < e -> exists u' f' : X -> R,
    L u' /\ L f' /\ N u' <= rho * N f' /\
    N (fun x => u x - u' x) < e /\ N (fun x => f' x - f x) < e) ->
  N u <= rho * N f.
Proof.
move=> hR hu hf hA.
case: (leP (N u) (rho * N f))=> // hBad.
pose e := (N u - rho * N f) / (1 + rho).
have hDen : 0 < 1 + rho by lra.
have he : 0 < e by rewrite /e divr_gt0 // subr_gt0.
have [u' [f' [hu' [hf' [hP [hU hF]]]]]] := hA _ he.
have huD := @total_scalar_lp_subtract R X mu hm p%:E u u' hu hu'.
have hfD := @total_scalar_lp_subtract R X mu hm p%:E f' f hf' hf.
have hU' := function_seminorm_triangle hL huD hu'.
have hF' := function_seminorm_triangle hL hfD hf.
have hEqU : (fun x => u x - u' x + u' x) = u by apply: funext=> x; rewrite subrK.
have hEqF : (fun x => f' x - f x + f x) = f' by apply: funext=> x; rewrite subrK.
rewrite hEqU in hU'; rewrite hEqF in hF'.
have hF'' : rho * N f' <= rho * (N (fun x => f' x - f x) + N f).
  exact: (@ler_wpM2l R rho hR _ _ hF').
have heEq : (1 + rho) * e = N u - rho * N f.
  by rewrite /e mulrCA mulfV ?mulr1 // gt_eqF.
have hUC : N (fun x => u x - u' x) + N u' < e + N u'.
  by rewrite ltrD2r.
have hUL : N u < e + N u' := le_lt_trans hU' hUC.
have hFL : rho * N f' <= rho * (e + N f).
  have hFC : N (fun x => f' x - f x) + N f <= e + N f by rewrite lerD2r ltW.
  exact: (le_trans hF'' (@ler_wpM2l R rho hR _ _ hFC)).
have hContra : N u < e + rho * (e + N f).
  have hBound : e + N u' <= e + rho * (e + N f).
    by rewrite lerD2l; exact: le_trans hP hFL.
  exact: lt_le_trans hUL hBound.
have heCancel : e + rho * (e + N f) = N u by nra.
by rewrite heCancel ltxx in hContra.
Qed.
End PoincareNorm.
