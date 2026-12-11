(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    The uniform limit of classical approximants represents their
    Lebesgue-space limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric RealMetricBackground NormPowerScalar
  MeasureUP MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialFunctionLimitUP
  MeasurableFunctionUP MeasurableTotalLimits MeasureLpZero MeasureLpNorm
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpLattice
  TotalScalarLpLowerSemicontinuity VectorDaniellPairingMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyRepresentative.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation T := (real_norm_metric_space (scalar_absolute_value_norm R)).
Variable U : set X.

Lemma gt_7_26_uniform_limit_almost_represents (u : nat -> X -> R) (f h : X -> R) :
  1 <= p -> measure_almost_everywhere mu U -> (forall n, L (u n)) -> L f ->
  (forall e : R, 0 < e -> exists j, forall n, (j <= n)%N ->
    N (fun x => u n x-f x) < e) ->
  (forall e : R, 0 < e -> exists j, forall n, (j <= n)%N ->
    forall x, U x -> `|u n x-h x| < e) ->
  measure_almost_everywhere mu [set x | h x=f x].
Proof.
move=> hp hU hu hf hL hUniform.
have hpE : (1%:E <= p%:E)%E by rewrite lee_fin.
pose d j x := u j x-f x.
pose g x := h x-f x.
have hd j : L (d j) := @total_scalar_lp_subtract R X mu hm p%:E _ _ (hu j) hf.
have hPoint j x : U x -> (fun k => (d (j+k)%N x : T)) @ \oo --> (g x : T).
  move=> hx.
  apply: (@continuous_cvg nat (real_line_metric R) T _ _
    (fun k => (d (j+k)%N x : real_line_metric R))
    (fun z : real_line_metric R => (z : T)) (g x)).
  - exact: (@real_scalar_norm_identity_continuous R (g x)).
  apply: (@real_line_cvg_eps R).
  move=> e he; have [l hl] := hUniform e he.
  exists l=> k hk.
  have eD : d (j+k)%N x-g x = u (j+k)%N x-h x.
    by rewrite /d /g opprB addrA subrK.
  rewrite eD.
  exact: (hl (j+k)%N (leq_trans hk (leq_addl j k)) x hx).
have hg : is_measure_measurable_function mu (total_scalar_function g).
  exact: (@measurable_total_functions_almost_limit R X T mu hm
    (fun j x => d (0+j)%N x) g U (fun j => (hd (0+j)%N).2.1) hU (hPoint 0%N)).
have hBound e : 0 < e -> (total_scalar_lp_norm mu p%:E g <= e%:E)%E.
  move=> he; have [j hj] := hL e he.
  apply: (@total_scalar_lp_limit_uniform_bound R X mu hm p%:E
    (fun k => d (j+k)%N) g e hpE (fun k => (hd _).2.1) hg).
  - apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hU)=> x hx.
    exists (fun k => (d (j+k)%N x : T)), (g x : T); split; first by [].
    split; first by [].
    exact: hPoint.
  move=> k; rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm p%:E _ (hd _)) lee_fin.
  exact: ltW (hj _ (leq_addr k j)).
have hgN := @measure_lp_norm_nonnegative R X R^o (fun z : R^o => `|z|)
  (@scalar_absolute_value_norm R) mu p (total_scalar_function g) hm hp hg.
have h0 : measure_lp_norm mu (fun z : R^o => (`|z|)%R) p (total_scalar_function g) = 0%E.
  apply/eqP; rewrite eq_le hgN andbT.
  have hOne := hBound 1 ltr01.
  change (is_true (measure_lp_norm mu (fun z : R^o => (`|z|)%R) p (total_scalar_function g) <= 1%:E)%E) in hOne.
  have hFin : measure_lp_norm mu (fun z : R^o => (`|z|)%R) p (total_scalar_function g) \is a fin_num.
    rewrite ge0_fin_numE //; exact: le_lt_trans hOne (ltry _).
  pose b := fine (measure_lp_norm mu (fun z : R^o => (`|z|)%R) p (total_scalar_function g)).
  have eb : measure_lp_norm mu (fun z : R^o => (`|z|)%R) p (total_scalar_function g) = b%:E
    by rewrite /b fineK.
  rewrite eb lee_fin leNgt; apply/negP=> hb.
  have hHalf := hBound (b/2) (divr_gt0 hb (ltr0n R 2)).
  change (is_true (measure_lp_norm mu (fun z : R^o => (`|z|)%R) p (total_scalar_function g) <= (b/2)%:E)%E) in hHalf.
  have hb2 : b/2 < b by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  by rewrite eb lee_fin (lt_geF hb2) in hHalf.
have hAE := @zero_lp_norm_almost_zero R X R^o (fun z : R^o => `|z|)
  (@scalar_absolute_value_norm R) mu hm p (total_scalar_function g) hp hg h0.
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAE)=> x [a [ha hZero]].
have e : g x=a := ha.
have hZero' : (0 : R)=a := hZero.
have hZ : h x-f x=0 := eq_trans e (esym hZero').
by move/eqP: hZ; rewrite subr_eq0=> /eqP.
Qed.
End MorreyRepresentative.
