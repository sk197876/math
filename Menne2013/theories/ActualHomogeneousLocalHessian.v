(** Menne (2013), Lemma 3.6, p. 725. Use the actual
    homogeneous equation to obtain a weak Hessian on every
    strict interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom SphereIntegralParametric InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  FiniteCoordinates NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanGramDifferentialAlgebra
  RealMetricBackground BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower RealPowerContinuity
  MeasureIntegralGraphEquivalence RadialHolderExtensionPolar SummableRealFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative PotentialMorreyMollification.
From Federer Require Import MetricProductBackground NormMetric ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearOne NormHigherDifferentialUP.
From Federer Require Import MeasureAlmostUP AdmissibleDeformationRectifiableRestriction
  RestrictedApproximateTangent TotalScalarLpClosure.
From GT2001 Require Import SobolevQuotientIntegration MollificationLpRestriction.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import BorelShiftedHomogeneousCoefficients
  ShiftedQuotientLpEstimate BallWeakDifferenceQuotient HessianCoordinateQuotientBound.
From Menne2013 Require Import NonnegativeMomentRestriction
  HomogeneousNonlinearRestriction StrictBallWeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ActualHomogeneousLocalHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation E := (real_norm_metric_space GH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation first D z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f c := (is_measure_integral (mu W) (real_total_integrand f) c%:E).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation L2 W := (L W (2:R)).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Dq z h F := (fun x : X => h^-1*:(F (z+x)-F x)).
Local Notation Len F := (fun x : X => NH (F x)).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmp : m%:R < p).

Theorem menne_3_6_actual_homogeneous_local_hessian :
  exists (A0 : A) (eps : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\
  forall (G : H -> R^o) (D : forall j, H -> Z j) (Hess : H -> A) L0 M0,
    (forall j x, has_norm_higher_differential NH ev ZN setT G j x (D j x)) ->
    (forall z t, Hess z t=ev 2%N [ffun j => tnth t j] (D 2%N z)) ->
    0 <= L0 -> 0 <= M0 ->
    (forall z, ZN 2%N (D 2%N z) <= M0) ->
    (forall z, (op (Hess z) <= M0%:E)%E) ->
    (forall z, (op (Hess z-A0)%R <= eps%:E)%E) ->
    (forall z y, (op (Hess z-Hess y)%R <= (L0*NH (z-y))%:E)%E) ->
  forall (a : T) r (v : X -> Y) (F : T -> E) b,
    0 < r -> is_borel_function F ->
    (forall j, L2 (B a r) (fun x => v x j)) ->
    (forall i j, L2 (B a r) (fun x => F x (ex i) j) /\
      has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => F x (ex i) j)) ->
    I (B a r) (Len F) b ->
    (forall phi, is_elliptic_system_test (B a r) phi ->
      I (B a r) (fun x => first D (F x) (d (B a r) phi x)) 0) ->
    forall s, 0 < s -> s < r ->
    forall e i j, exists w : X -> R,
      L (B a s) p w /\
      has_weak_derivative (hB a s) (gt_one_coordinate_multiindex e) (fun x => F x (ex i) j) w.
Proof.
have [A0 [eps [G0 [hRef [he [hG0 hQuot]]]]]] :=
  @menne_3_6_shifted_quotient_lp_estimate R n k p hp hmp.
exists A0,eps; split; first exact hRef.
split; first exact he.
move=> G D Hess L0 M0 hD hEval hL hM hD2 hH2 hClose hLip a r v F b hr hBF hv hWeak hb hSta.
move=> s hs hsr e i j.
pose f (x : X) := F x (ex i) j.
pose Q h := @gt_7_24_difference_quotient R m (ex e) h f.
pose z h := h*:ex e.
have hZ h : 0 < h -> NX (z h) <= h.
  by move=> hh; rewrite /z inner_normZ coordinate_basis_inner_norm mulr1 (ger0_norm (ltW hh)).
have eQ h : Q h = (fun x => Dq (z h) h F x (ex i) j).
  apply: funext=> x.
  rewrite /Q /gt_7_24_difference_quotient hom_scaleE ffunE [x+z h]addrC.
  have eX : (F (z h+x)-F x) (ex i)=F (z h+x) (ex i)-F x (ex i).
    by rewrite -[(-F x)]scaleN1r hom_addE hom_scaleE scaleN1r.
  by rewrite eX !ffunE.
have hf : L2 (B a s) f.
  exact: (@gt_ball_lp_restriction R m a 2 s r f (ler1n R 2) (ltW hsr) (hWeak i j).1).1.
apply: (@menne_3_6_strict_ball_weak_derivative_from_local_quotients R m a r s p f e hs hsr hp hf).
- move=> h hh hhS.
  have hhR : h < r by lra.
  have [_ [hW _]] := @menne_3_6_ball_weak_difference_quotient R m k a r h (z h) v F
    isT hh hhR (hZ _ hh) hv hWeak.
  change (L2 (B a s) (Q h)).
  rewrite eQ.
  exact: (@gt_ball_lp_restriction R m a 2 s (r-h) _ (ler1n R 2)
    ltac:(lra) (hW i j).1).1.
move=> c rho hRho hSub.
pose U := B c rho.
pose W := B a r.
have hUM := @gt_ball_lebesgue_measurable R m c rho.
have hEqM : measure_restrict (mu W) U=mu U.
  by rewrite measure_restrict_intersection setIidr.
have hUM' := @measure_restrict_measurable R T Leb W U hUM.
have hLps y : L2 W y -> L2 U y.
  move=> hy.
  have h := @gt_7_2_restriction_lp_bound R T (mu W) (hm W) 2 (ler1n R 2) U hUM' y hy.
  by rewrite hEqM in h; exact: h.1.
have hW0 i0 j0 : L2 U (fun x => F x (ex i0) j0) /\
  has_weak_derivative (hB c rho) (gt_one_coordinate_multiindex i0) (fun x => v x j0) (fun x => F x (ex i0) j0).
  split; first exact: hLps (hWeak i0 j0).1.
  exact: (@giusti_10_3_weak_derivative_restrict R m U W (hB c rho) (hB a r) hSub 1%N
    (gt_one_coordinate_multiindex i0) _ _ (hWeak i0 j0).2).
have hLen0 x : 0 <= Len F x := inner_norm_nonnegative hH (F x).
have [b0 [hb0 _]] := @menne_3_6_nonnegative_moment_restrict R T (mu W) (hm W) U
  (Len F) b hUM' hLen0 hb.
rewrite hEqM in hb0.
have hb00 : 0 <= b0.
  have h := @total_integral_nonnegative R T (mu U) _ _ (hm U) hLen0 hb0.
  by move: h; rewrite lee_fin.
have hSta0 := @menne_3_6_homogeneous_nonlinear_equation_restrict R m k W U A0
  (fun z => first D z) F (hB a r) hSub hUM hRef hSta.
have [C [hBc [hNear hShift]]] := @menne_3_6_borel_shifted_homogeneous_coefficients R m k G D hD
  A0 Hess hRef hEval L0 M0 eps hL hM hD2 hH2 hClose hLip c rho F hBF hSta0.
pose sigma := m%:R+1-m%:R/p.
have hP0 : 0 < p := lt_le_trans (ltr0n R 2) hp.
have hmp' : m%:R/p < 1 by rewrite ltr_pdivrMr ?mul1r.
have hSigma : 0 < sigma by rewrite /sigma; have h := ler0n R m; lra.
have eExp : (-m%:R-1+m%:R/p : R) = -sigma by rewrite /sigma; ring.
exists (G0*real_power (rho/2) (-sigma)*b0); split.
- exact (mulr_ge0 (mulr_ge0 (ltW hG0) (real_power_nonnegative _ _)) hb00).
move=> h hh hhHalf.
have hhR : h < rho by lra.
have hUQ x : B c (rho-h) x -> (op (A0-C (z h) x)%R <= eps%:E)%E by move=> _; exact: hNear.
have hVU j0 := hLps _ (hv j0).
have [hLP hN] := hQuot c rho h (z h) v F (C (z h)) b0
  hh hhR (hZ _ hh) hUQ (hBc (z h)) hVU hW0 hb0 (hShift h (z h) hh (hZ _ hh)).
have [_ [hL2 _]] := @menne_3_6_ball_weak_difference_quotient R m k c rho h (z h) v F
  isT hh hhR (hZ _ hh) hVU hW0.
pose V := B c ((rho-h)/2).
have hL2V : L2 V (Q h).
  rewrite eQ.
  exact: (@gt_ball_lp_restriction R m c 2 ((rho-h)/2) (rho-h) _ (ler1n R 2)
    ltac:(lra) (hL2 i j).1).1.
have hDom x : `|Q h x| <= `|Len (Dq (z h) h F) x|.
  rewrite eQ (ger0_norm (inner_norm_nonnegative hH _)).
  exact: (@menne_3_6_gradient_coordinate_length R m k _ i j).
have hQp := @total_scalar_lp_domination R T (mu V) (hm V) p%:E _ _ hLP hL2V.2.1 hDom.
have hQn := @finite_total_scalar_lp_norm_order R T (mu V) (hm V) p%:E _ _ hQp hLP hDom.
have hp1 := le_trans (ler1n R 2) hp.
have hRV : rho/4 <= (rho-h)/2 by lra.
have [hIn hNIn] := @gt_ball_lp_restriction R m c p (rho/4) ((rho-h)/2) _ hp1 hRV hQp.
split; first exact hIn.
apply: le_trans hNIn (le_trans hQn (le_trans hN _)).
have hPos : 0 < rho/2 by rewrite divr_gt0 ?ltr0n.
have hLe : rho/2 <= rho-h by lra.
have hX1 : real_power (rho/2) sigma \is Num.pos by rewrite posrE real_power_strictly_positive.
have hX2 : real_power (rho-h) sigma \is Num.pos.
  by rewrite posrE real_power_strictly_positive ?subr_gt0.
have hP : real_power (rho-h) (-sigma) <= real_power (rho/2) (-sigma).
  rewrite !real_power_negative_exponent ?subr_gt0 // (lef_pV2 hX2 hX1).
  exact: real_power_monotone (ltW hPos) hLe hSigma.
rewrite eExp; exact (ler_wpM2r hb00 (ler_wpM2l (ltW hG0) hP)).
Qed.
End ActualHomogeneousLocalHessian.
