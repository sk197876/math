(** Federer (1969), 4.5.15, p. 511. The two density masses
    are summable, and their sum has finite critical power. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra ring
  num_normedtype pseudometric_normed_Zmodule normed_module realfun.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes RealMetricBackground
  MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  RealPower RealPowerNaturalHausdorff EssentialKernelRadialPowerIntegral
  SubgraphCriticalLogProfile SubgraphCriticalProfileBounds SubgraphCriticalProfileContinuity
  SubgraphCriticalRadialHeight SubgraphCriticalRadialIntegral SubgraphCriticalRadialMeasurability
  SubgraphCriticalCutoffMeasurable SubgraphCriticalIntegrability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalMassIntegrability.
Variables (R : realType) (j : nat).
Local Notation n := j.+2.
Local Notation X := (R_n R n).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation h := (@subgraph_critical_log_profile R).
Local Notation d := (@subgraph_critical_log_decay R).
Local Notation f := (@subgraph_critical_height R n).
Local Notation G := (@subgraph_critical_gradient R n).
Local Notation L := (real_line_metric R).

(** Source for [subgraph_critical_height_summable]: the q=1 case of
    the finite-power assertion of Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_height_summable :
  is_measure_summable Leb (real_total_integrand f).
Proof.
have [a [_ ha]] := @subgraph_critical_height_power_integral R j 1 (lexx 1).
have eF : (fun x => real_power (f x) 1) = f.
  by apply: funext=> x; rewrite real_power_one_exponent ?subgraph_critical_height_nonnegative.
by exists a; rewrite eF in ha.
Qed.

(** Source for [subgraph_critical_gradient_summable]: the finite
    support and finite L^n integral of Df in Federer 4.5.15, p. 511,
    give finite mass for the boundary density. *)
Lemma subgraph_critical_gradient_summable :
  is_measure_summable Leb (real_total_integrand (fun x => N (G x))).
Proof.
have [a [_ [_ ha]]] := @subgraph_critical_gradient_power_integral R j.
have hk : 0 < k := (andP (@subgraph_critical_log_radius_range R)).1.
have hn : (0 < n)%N := ltn0Sn j.+1.
have hn0 : 0 < (n%:R : R) + 0 by rewrite addr0 ltr0n.
pose Q := @essential_kernel_ball_power_integrand R n 0 k.
have hQ := @essential_kernel_ball_power_integral R n 0 k hn hn0 hk.
have hSum := @real_total_integral_add R X Leb hLeb Q (fun x => (N (G x))^+n) _ _ hQ ha.
have hMeas : is_measure_measurable_function Leb (real_total_integrand (fun x => N (G x))).
  have eN : (fun x => N (G x)) =
      (fun x => if 0 < N x < k then (d (N x))^+1 else 0).
    by apply: funext=> x; rewrite subgraph_critical_gradient_norm exprS expr0 mulr1.
  rewrite eN; exact: subgraph_critical_decay_power_measurable.
have h0 x : 0 <= N (G x) := inner_norm_nonnegative _ _.
have hLe x : N (G x) <= Q x + (N (G x))^+n.
  rewrite subgraph_critical_gradient_norm /Q /essential_kernel_ball_power_integrand.
  case: ifP=> [/andP [hr hrk]|_].
  - rewrite hr (ltW hrk) /= real_power_zero_exponent.
    case: (leP (d (N x)) 1)=> hD.
    * have hD0 := @subgraph_critical_log_decay_positive R (N x) hr.
      apply: (le_trans hD); by rewrite lerDl exprn_ge0 ?ltW.
    * have hD0 := ltW (lt_trans ltr01 hD).
      have hP := lerXn2r j.+1 ler01 hD0 (ltW hD).
      rewrite expr1n in hP.
      have hPow := ler_wpM2l hD0 hP.
      rewrite mulr1 -exprS in hPow.
      apply: (le_trans hPow); by rewrite lerDr ler01.
  - rewrite exprS mul0r addr0.
    case: ifP=> // _; exact: real_power_nonnegative.
have [b [_ hb]] := subgraph_critical_nonnegative_integral_comparison hLeb hMeas h0 hLe hSum.
by exists b.
Qed.

(** Source for [subgraph_critical_total_density_integral]: the
    quantity integrated in the definition of gamma in Federer
    4.5.15, p. 511. The two nonnegative density norms provide an
    integrable majorant for the critical power of their sum. *)
Theorem subgraph_critical_total_density_integral :
  exists a : R, 0 <= a /\ is_measure_integral Leb
    (real_total_integrand (fun x => (f x + N (G x))^+n)) a%:E.
Proof.
have hn1 : 1 <= (n%:R : R) by rewrite ler1n.
have [a [_ ha]] := @subgraph_critical_height_power_integral R j n%:R hn1.
have eF : (fun x => real_power (f x) n%:R) = (fun x => (f x)^+n).
  by apply: funext=> x; rewrite real_power_natural_exponent ?subgraph_critical_height_nonnegative.
rewrite eF in ha.
have [b [_ [_ hb]]] := @subgraph_critical_gradient_power_integral R j.
have hAB := @real_total_integral_add R X Leb hLeb _ _ _ _ ha hb.
have hScale := @real_total_integral_scale R X Leb hLeb _ _ ((2 : R)^+n) hAB.
pose F x := (f x+N (G x))^+n.
have eCut : F = (fun x => if 0 < N x < k then (h (N x)+d (N x))^+n else 0).
  apply: funext=> x; rewrite /F subgraph_critical_gradient_norm /subgraph_critical_height.
  by case: ifP=> // _; rewrite addr0 exprS mul0r.
have hMeas : is_measure_measurable_function Leb (real_total_integrand F).
  rewrite eCut.
  have hu : continuous (fun x : E => (N x : L)) := @subgraph_critical_norm_continuous R n.
  apply: (@subgraph_critical_scalar_cutoff_measurable R E Leb hLeb
    (@euclidean_borel_measurable R n) (fun x => 0 < N x < k)
    (fun x => (h (N x)+d (N x))^+n)).
  - exact: subgraph_critical_radial_band_borel hu.
  - move=> x hx.
    have hr := (andP hx).1.
    have hf := continuous_comp (hu x) (@subgraph_critical_log_profile_continuous R _ hr).
    have hg := continuous_comp (hu x) (@subgraph_critical_log_decay_continuous R _ hr).
    have hNat : continuous (fun t : L => (t^+n : L)) by move=> t; exact: exprn_continuous.
    exact: (continuous_comp (cvgD hf hg) (hNat (h (N x)+d (N x)))).
have hPos x : 0 <= f x+N (G x) :=
  addr_ge0 (subgraph_critical_height_nonnegative x) (inner_norm_nonnegative _ _).
have hF0 x : 0 <= F x := exprn_ge0 _ (hPos x).
have hLe x : F x <= (2 : R)^+n*((f x)^+n+(N (G x))^+n).
  pose u := Num.max (f x) (N (G x)).
  have hu1 : f x <= u by rewrite /u le_max lexx.
  have hu2 : N (G x) <= u by rewrite /u le_max lexx orbT.
  have h12 := lerD hu1 hu2.
  have h2u : u+u = 2*u by ring.
  rewrite h2u in h12.
  have hP : (f x + N (G x))^+n <= (2*u)^+n :=
    lerXn2r n (hPos x) (le_trans (hPos x) h12) h12.
  rewrite exprMn in hP.
  apply: (le_trans hP (ler_wpM2l (exprn_ge0 _ (ler0n R 2)) _)).
  rewrite /u maxEle; case: ifP=> _.
  - by rewrite lerDr exprn_ge0 ?subgraph_critical_height_nonnegative.
  - by rewrite lerDl exprn_ge0 ?inner_norm_nonnegative.
have [c [hc hC]] := subgraph_critical_nonnegative_integral_comparison hLeb hMeas hF0 hLe hScale.
by exists c; split=> //; exact: (andP hc).1.
Qed.
End SubgraphCriticalMassIntegrability.
