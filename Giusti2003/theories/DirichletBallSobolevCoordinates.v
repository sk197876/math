(** Giusti (2003), section 10.4, equation (10.63).
    The weak derivatives of the same unit-ball Poisson solution
    give a second-order Sobolev family with quantitative bounds
    at the exponent used in the adjoint estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates NormDifferentialUP
  EuclideanBallVolume EllipticInwardBalls CoveringFamilyUP MetricClosedBalls ClassOneWeakHarmonic
  EuclideanDistributionMeasureContext BorelFunctionBasic MeasurableTotalBasic
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SobolevSquareIntegral RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From GT2001 Require Import SobolevSpaces SobolevCoordinateFamilies.
From Giusti2003 Require Import DirichletBallPoissonData DirichletBallHessianInterpolation
  StampacchiaClosedBallRestriction StampacchiaFiniteMeasureInclusion DirichletGradientAssembly.
From Giusti2003 Require Import DirichletPoissonDataScalarEstimates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LaplaceBallCoordinates.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space (inner_norm_real_norm hY)).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation B := [set x : E | `|x|<1].
Local Notation C := (@metric_closed_ball R E (0:E) 1).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation V0 := (@euclidean_unit_ball_volume R m).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation L p := (total_scalar_lp (mu B) p%:E).
Local Notation N p := (finite_total_scalar_lp_norm (mu B) p%:E).
Local Notation Col W := (fun i x => @giusti_10_61_assemble_gradient R m k (fun l j => W l i j x)).

Theorem giusti_10_63_unit_ball_poisson_sobolev_coordinates p :
  2 <= p -> m%:R < p ->
  exists K H0 C0 (hB : forall x, B x -> norm_domain_interior NX B x), 0 <= K /\ 0 <= H0 /\ 0 <= C0 /\
    forall (g : X -> Y) a, is_measure_measurable_function (mu B) (partial_function_total (g : E -> YN)) ->
    I B (fun x => real_power (NY (g x)) p) a ->
    exists P : @giusti_10_63_poisson_data R n k hB K H0 g,
      (forall j, @in_sobolev_space R m B hB 2%N p (fun x => poisson_value P x j) /\
        N p (fun x => poisson_value P x j) <= C0*real_power a p^-1) /\
      (forall i j, L p (fun x => poisson_gradient P x (e i) j) /\
        N p (fun x => poisson_gradient P x (e i) j) <= C0*real_power a p^-1) /\
      (forall i l j, L p (poisson_hessian P i l j) /\
        N p (poisson_hessian P i l j) <= C0*real_power a p^-1).
Proof.
move=> hp hMp.
have [K [H0 [Kp [hB [hK [hH0 [hKp hInterp]]]]]]] := @giusti_10_63_unit_ball_hessian_interpolation R n k p hp.
have [C1 [C2 [hC1 [hC2 hSc]]]] := @giusti_10_63_poisson_data_scalar_estimates R n k hB K H0 p hp hMp hH0.
pose Cq := 1+Num.sqrt (real_power V0 (1-2/p)).
pose Ch := real_power Kp p^-1.
pose Co := (1+C1+C2)*(Cq+Ch).
have hCh : 0 <= Ch := real_power_nonnegative _ _.
have hCq : 0 <= Cq by rewrite /Cq addr_ge0 ?ler01 ?sqrtr_ge0.
have hCo : 0 <= Co by rewrite /Co mulr_ge0 ?addr_ge0 ?ler01.
exists K,H0,Co,hB; split=> //; split=> //; split=> // g a hg ha.
have hE : B = metric_open_ball (0:E) 1.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have eMu : mu C=mu B by rewrite hE; exact: (@giusti_10_63_closed_ball_restricted_measure R m (0:E) 1 ltr01).
have hBM := @elliptic_open_ball_measurable R m (0:E) 1.
rewrite -hE in hBM.
have hVol : mu B setT=V0%:E.
  by rewrite hE /measure_restrict setIT elliptic_open_ball_measure // expr1n mulr1.
have hV0 := (euclidean_unit_ball_volumeE R m).2.
have ha0 : 0 <= a.
  have h := @total_integral_nonnegative R E (mu B) _ _ (hm B) (fun x => real_power_nonnegative _ _) ha.
  by rewrite lee_fin in h.
have [P hP] := @hInterp g a ltac:(by rewrite eMu) ltac:(by rewrite eMu).
pose t := real_power a p^-1.
have ht0 : 0 <= t := real_power_nonnegative _ _.
have hp0 : 0 < p := lt_le_trans (ltr0n R 2) hp.
pose f2 := poisson_load_moment P.
have hF2 : I B (fun x => (NY (g x))^+2) f2 := poisson_load_quadratic P.
have hF20 : 0 <= f2.
  have h := @total_integral_nonnegative R E (mu B) _ _ (hm B) (fun x => sqr_ge0 _) hF2.
  by rewrite lee_fin in h.
have hQ : Num.sqrt f2 <= Cq*t.
  have [hp2|hp2] := eqVneq p 2.
  - have hEq : a=f2.
      apply: EFin_inj.
      have eF : (fun x => real_power (NY (g x)) p)=(fun x => (NY (g x))^+2).
        by apply: funext=> x; rewrite hp2 real_power_natural_exponent ?inner_norm_nonnegative.
      rewrite eF in ha.
      exact: measure_integral_unique ha hF2.
    rewrite /t hp2 hEq sobolev_square_root_power //.
    rewrite -{1}(mul1r (Num.sqrt f2)).
    by apply: (@ler_wpM2r R _ (sqrtr_ge0 f2)); rewrite /Cq lerDl sqrtr_ge0.
  have h2p : 2 < p by rewrite lt_neqAle eq_sym hp2 hp.
  have [q [_ [hq hQ]]] := @giusti_2_14_lower_moment_bound R E (mu B) (hm B)
    (fun x => NY (g x)) V0 2 p a (ltW hV0) hVol (ltr0n R 2) h2p
    (fun x => inner_norm_nonnegative hY _) ha.
  have eF : (fun x => real_power (NY (g x)) 2)=(fun x => (NY (g x))^+2).
    by apply: funext=> x; rewrite real_power_natural_exponent ?inner_norm_nonnegative.
  rewrite eF in hq.
  have eqf : f2=q := EFin_inj (measure_integral_unique hF2 hq).
  have hR : 0 <= real_power a (2/p)*real_power V0 (1-2/p) by rewrite mulr_ge0 ?real_power_nonnegative.
  have hRt : Num.sqrt (real_power a (2/p))=t.
    rewrite -(@sobolev_square_root_power R _ (real_power_nonnegative _ _))
      real_power_positive_iterate ?real_power_nonnegative ?divr_gt0 ?invr_gt0 ?ltr0n //.
    have eP : 2/p*(2:R)^-1 = p^-1.
      by rewrite mulrAC mulfV ?mul1r ?pnatr_eq0.
    by rewrite eP.
  have h : Num.sqrt (real_power a (2/p)*real_power V0 (1-2/p)) =
      Num.sqrt (real_power a (2/p))*Num.sqrt (real_power V0 (1-2/p)).
    by rewrite sqrtrM ?real_power_nonnegative.
  have hLe : Num.sqrt f2 <= Num.sqrt (real_power a (2/p)*real_power V0 (1-2/p)) by rewrite ler_sqrt // eqf.
  apply: le_trans hLe _.
  rewrite h hRt mulrC /Cq.
  by apply: (@ler_wpM2r R _ ht0); rewrite lerDr ler01.
have hH i : exists b, I B (fun x => real_power (NH (Col (poisson_hessian P) i x)) p) b /\
    b <= real_power (Ch*t) p.
  have [b [hb /andP[_ hBq]]] := hP i.
  exists b; split=> //.
  by rewrite real_power_product ?real_power_nonnegative // /Ch /t !real_power_inverse_power.
have [hW [hF hU]] := @hSc g P (Ch*t) (Cq*t) (mulr_ge0 hCh ht0) (mulr_ge0 hCq ht0) hQ hH.
have hScale C3 : 0 <= C3 -> C3 <= 1+C1+C2 ->
    C3*(Cq*t+Ch*t) <= Co*t.
  move=> hC3 hC3B.
  have e0 : C3*(Cq*t+Ch*t) = C3*(Cq+Ch)*t by ring.
  rewrite e0 /Co.
  exact: (@ler_wpM2r R _ ht0 _ _
    (@ler_wpM2r R _ (addr_ge0 hCq hCh) _ _ hC3B)).
have hC1B : C1 <= 1+C1+C2 by rewrite [1+C1]addrC -addrA lerDl addr_ge0 ?ler01.
have hC2B : C2 <= 1+C1+C2 by rewrite lerDr addr_ge0 ?ler01.
have hHB : Ch*t <= Co*t.
  apply: (@ler_wpM2r R _ ht0).
  have h0 : 1 <= 1+C1+C2 by rewrite -addrA lerDl addr_ge0.
  have h1 := @ler_wpM2r R _ (addr_ge0 hCq hCh) _ _ h0.
  rewrite mul1r in h1.
  apply: le_trans _ h1.
  by rewrite lerDr.
exists P; split.
- move=> j; split; last exact: le_trans (hU j).2 (@hScale C2 hC2 hC2B).
  have [D [hD _]] := @gt_7_22_sobolev_family_from_coordinate_derivatives R m B hB hBM 2%N p V0
    (fun x => poisson_value P x j) (fun i x => poisson_gradient P x (e i) j)
    (fun i l => poisson_hessian P l i j) (leqnn 2) (lt_le_trans (ltr1n R 2) hp)
    (ltW hV0) hVol (hU j).1
    (fun i => conj (poisson_first_derivative P i j) (hF i j).1)
    (fun _ i l => conj (poisson_second_derivative P l i j).2 (hW l i j).1).
  by exists D.
split.
- by move=> i j; exact: conj (hF i j).1 (le_trans (hF i j).2 (@hScale C1 hC1 hC1B)).
by move=> i l j; exact: conj (hW i l j).1 (le_trans (hW i l j).2 hHB).
Qed.
End LaplaceBallCoordinates.
