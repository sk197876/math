(** Federer (1969), 5.2.11, p. 550, first lines: the growth of the square
    norms |F|_{0,rho} of a continuous map F : R^m -> R^(n-m) with
    |F(x)| <= C |x|^(1-m) whenever |x| >= r_0. There is L < oo with
      |F|_{0,rho} <= L rho^(1/2)    for 0 < rho < oo;
    in particular rho^(-1) |F|_{0,2 rho} approaches 0 as rho approaches oo,
    which is the property of Q * DE used on p. 550 to let r approach oo in
    the basic estimate of 5.2.3. Indeed |F(x)|^2 <= P |x|^(1-m) for x <> 0,
    and int_{B(0,rho)} |x|^(1-m) dL^m x = H^(m-1)(S^(m-1)) rho by the polar
    formula of 5.2.8, p. 544 (3.2.13, p. 250). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity NormClassZeroArithmetic
  NormCompactFunctionBound EuclideanNormClosedBalls CoveringFamilyUP
  MetricClosedBalls MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP
  MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralComparison RestrictedIntegralIdentity SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci EuclideanLebesgueDimensions RealPower
  RealPowerSuccessor RealPowerNaturalHausdorff ExtendedPositivePower
  EssentialHomogeneityUP HausdorffMeasure SphereConstantIntegral
  HomogeneousAnnulusPolar LaplacianConvolutionCritical
  EuclideanLinearGroupCovariance EuclideanBallVolume EllipticL2
  EllipticL2SquaredIntegral
  ClassOneWeakHarmonic Federer5214Lemmas.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticDecayBallNorm.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation Ft g := (partial_function_total (fun x : T => (g x : TY))).
Local Notation ball r := (@metric_closed_ball R NT 0 r).
Local Notation absN := (fun t : R^o => `|t|).
Local Notation habs := (@scalar_absolute_value_norm R).
Local Notation sigma := (sphere_mass R m).

Let punctured_interior (z : X) : z != 0 ->
  norm_domain_interior NX (fun w : X => is_true (w != 0)) z.
Proof.
move=> hz; exists (NX z); split; first by rewrite inner_norm_gt0.
move=> h hh; apply/negP=> /eqP hzh.
have hE : h = - z by rewrite -[RHS]addr0 -hzh addKr.
by move: hh; rewrite hE inner_normN ltxx.
Qed.

(** int_{B(0,rho)} |x|^(1-m) dL^m x = H^(m-1)(S^(m-1)) rho, by the polar
    formula of Federer 5.2.8, p. 544, for the constant kernel 1 and the
    weight |x|^(1-m). *)
Let ball_weight_integral (hm0 : (0 < m)%N) (rho : R) : 0 < rho ->
  is_measure_integral mu (real_total_integrand (fun x : X =>
    if pselect (ball rho x) then real_power (NX x) (1 - m%:R) else 0))
    (sigma * rho)%:E.
Proof.
move=> hrho.
have hs : m%:R + 0 + (1 - m%:R) = 1 :> R by ring.
have hs0 : 0 < m%:R + 0 + (1 - m%:R) :> R by rewrite hs ltr01.
have hK : norm_class_zero NX absN (fun w : X => is_true (w != 0))
    (fun _ : X => (1 : R^o)).
  exact: (@norm_class_zero_constant R X R^o NX absN habs _ 1
    punctured_interior).
have hHom : kernel_positively_homogeneous 0 (fun _ : X => (1 : R^o)).
  by move=> x t _ _; rewrite real_power_zero_exponent scale1r.
have hKappa : is_measure_subset_integral
    (@hausdorff_measure R T (m - 1)) [set x : X | NX x = 1]
    (real_total_integrand (fun x : X => absN (1 : R^o))) sigma%:E.
  have h := @sphere_constant_subset_integral R m (m - 1) 1 1
    (fun x : X => absN (1 : R^o)) ler01 (fun x _ => normr1 _).
  by rewrite (sphere_massE R hm0) mul1e in h.
have h := @homogeneous_ball_polar_integral R m R^o absN habs
  (fun _ : X => (1 : R^o)) 0 (1 - m%:R) sigma rho hm0 hrho hs0 hK hHom hKappa.
rewrite hs real_power_one_exponent ?ltW // divr1 in h.
apply/pselect_cutoff_subset_integral.
suff -> : (fun x : X => real_power (NX x) (1 - m%:R)) =
  (fun w : X => real_power (NX w) (1 - m%:R) * absN (1 : R^o)) by [].
by apply: funext=> x; rewrite normr1 mulr1.
Qed.

(** Source for [elliptic_decay_ball_l2_bound]: Federer 5.2.11, p. 550,
    first lines: if F : R^m -> R^(n-m) is continuous and
    |F(x)| <= C |x|^(1-m) whenever |x| >= r_0, then
    |F|_{0,rho} <= L rho^(1/2) for some L < oo and all rho > 0. *)
Lemma elliptic_decay_ball_l2_bound (F : X -> Y) (C r0 : R) :
  (0 < m)%N -> norm_class_zero NX NY setT F ->
  (forall x, r0 <= NX x -> NY (F x) <= C * real_power (NX x) (1 - m%:R)) ->
  exists L : R, 0 <= L /\ forall rho, 0 < rho ->
    (elliptic_ball_l2_norm (0%R : T) rho (Ft F) <= (L * Num.sqrt rho)%:E)%E.
Proof.
move=> hm0 hF hDecay.
pose r1 := Num.max r0 1.
have hr1 : 1 <= r1 by rewrite le_max lexx orbT.
have hr0 : r0 <= r1 by rewrite le_max lexx.
have [Kb [hKb hNear]] := @norm_class_zero_compact_bounded R X Y NX NY GX GY
  setT (ball r1) F (@euclidean_norm_closed_ball_compact R m 0 r1)
  (fun _ _ => Logic.I) hF.
pose q x := real_power (NX x) (m%:R - 1).
pose p x := real_power (NX x) (1 - m%:R).
have hm1 : 0 <= m%:R - 1 :> R by rewrite subr_ge0 ler1n.
have hpq x : x != 0 -> p x * q x = 1.
  move=> hx; rewrite /p /q -real_power_add_exponents_positive.
    have -> : 1 - m%:R + (m%:R - 1) = 0 :> R by ring.
    by rewrite real_power_zero_exponent.
  by rewrite inner_norm_gt0.
have hq x y : NX x <= NX y -> q x <= q y.
  move=> hxy; rewrite /q.
  have [->|hpos] := eqVneq (m%:R - 1 : R) 0.
    by rewrite !real_power_zero_exponent.
  apply: real_power_monotone=> //; first exact: inner_norm_nonnegative.
  by rewrite lt_neqAle eq_sym hpos hm1.
have hp0 x : 0 <= p x := real_power_nonnegative _ _.
have hq0 x : 0 <= q x := real_power_nonnegative _ _.
pose P := Kb ^+ 2 * real_power r1 (m%:R - 1) + C ^+ 2.
have hP0 : 0 <= P.
  by apply: addr_ge0; [apply: mulr_ge0; [exact: sqr_ge0|
    exact: real_power_nonnegative]|exact: sqr_ge0].
have hPoint x : x != 0 -> NY (F x) ^+ 2 <= P * p x.
  move=> hx.
  have hpx := hp0 x.
  have h1 := hpq x hx.
  case: (lerP r1 (NX x))=> hxr.
  - have hFx := hDecay x (le_trans hr0 hxr).
    have hF0 : 0 <= NY (F x) := inner_norm_nonnegative hY _.
    have hCp : 0 <= C * p x := le_trans hF0 hFx.
    have hsq : NY (F x) ^+ 2 <= (C * p x) ^+ 2.
      by rewrite ler_pXn2r ?nnegrE.
    have hq1 : 1 <= q x.
      have h1q : real_power 1 (m%:R - 1) <= q x.
        rewrite /q; have [->|hpos] := eqVneq (m%:R - 1 : R) 0.
          by rewrite !real_power_zero_exponent.
        apply: real_power_monotone=> //; first exact: le_trans hr1 hxr.
        by rewrite lt_neqAle eq_sym hpos hm1.
      by rewrite real_power_one_base in h1q.
    have hp1 : p x <= 1.
      by rewrite -h1 ler_peMr.
    apply: le_trans hsq _.
    rewrite exprMn /P mulrDl; apply: ler_wpDl.
      by apply: mulr_ge0; [apply: mulr_ge0; [exact: sqr_ge0|
        exact: real_power_nonnegative]|].
    rewrite expr2 mulrA; apply: ler_piMr.
      exact: mulr_ge0 (sqr_ge0 C) hpx.
    exact: hp1.
  - have hxB : ball r1 x.
      change (NX (0 - x) <= r1).
      by rewrite sub0r inner_normN ltW.
    have hFx := hNear x hxB.
    have hF0 : 0 <= NY (F x) := inner_norm_nonnegative hY _.
    have hsq : NY (F x) ^+ 2 <= Kb ^+ 2.
      by rewrite ler_pXn2r ?nnegrE // ltW.
    have hqx : q x <= real_power r1 (m%:R - 1).
      have hr1N : 0 <= r1 := le_trans ler01 hr1.
      rewrite /q.
      have [->|hpos] := eqVneq (m%:R - 1 : R) 0.
        by rewrite !real_power_zero_exponent.
      apply: real_power_monotone=> //; first exact: inner_norm_nonnegative.
        exact: ltW.
      by rewrite lt_neqAle eq_sym hpos hm1.
    apply: le_trans hsq _.
    rewrite /P mulrDl; apply: ler_wpDr; first exact: mulr_ge0 (sqr_ge0 C) hpx.
    rewrite -mulrA; apply: ler_peMr; first exact: sqr_ge0.
    apply: le_trans (_ : p x * q x <= _); first by rewrite h1.
    by rewrite [p x * q x]mulrC; apply: ler_wpM2r.
exists (Num.sqrt (P * sigma)); split; first exact: sqrtr_ge0.
move=> rho hrho.
have hsig : 0 < sigma.
  rewrite /sphere_mass; apply: mulr_gt0; first by rewrite ltr0n.
  exact: (euclidean_unit_ball_volumeE R m).2.
pose nu := measure_restrict mu (metric_open_ball (0 : T) rho).
have hnu := measure_restrict_is_measure hm (metric_open_ball (0 : T) rho).
have hFm := elliptic_ball_l2_from_class_zero (W := setT) (b := (0 : T))
  (r := rho) (fun _ _ => Logic.I) hF.
have hSq := elliptic_total_l2_squared_integral hnu hFm.
have hSq' := (restricted_integral_zero_extension_iff hm _ _
  (elliptic_open_ball_measurable (0 : T) rho)).1 hSq.
have hI1 := (pselect_cutoff_subset_integral _ _ _ _).2 hSq'.
have hI2 := real_total_integral_scale hm P (ball_weight_integral hm0 hrho).
have hAE : measure_almost_everywhere mu (partial_extended_le_locus
    (real_total_integrand (fun x : X =>
      if pselect (metric_open_ball (0 : T) rho x) then NY (F x) ^+ 2
      else 0))
    (real_total_integrand (fun x : X => P *
      (if pselect (ball rho x) then real_power (NX x) (1 - m%:R) else 0)))).
  rewrite /measure_almost_everywhere.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  apply: (@le_trans _ _ (mu [set (0%R : T)])); last first.
    by rewrite (@euclidean_lebesgue_origin_null R m hm0).
  apply: (measure_mono hm)=> x hx; apply/eqP/negP=> hx0; apply: hx.
  have hxn : x != 0 by apply/negP.
  exists ((if pselect (metric_open_ball (0 : T) rho x) then NY (F x) ^+ 2
    else 0)%:E).
  exists ((P * (if pselect (ball rho x) then real_power (NX x) (1 - m%:R)
    else 0))%:E).
  split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin.
  case: (pselect (metric_open_ball (0 : T) rho x))=> hU.
    have hB : ball rho x.
      change (NX (0 - x) <= rho); apply: ltW.
      by move: hU; rewrite /metric_open_ball /= inner_metric_distanceE.
    case: (pselect (ball rho x))=> [hB'|hB']; first exact: hPoint x hxn.
    by exfalso; exact: hB' hB.
  apply: mulr_ge0=> //; case: (pselect (ball rho x))=> [hB'|hB'] //.
  exact: real_power_nonnegative.
have hle := measure_integral_monotone hm hI1 hI2 hAE.
have hn0 := elliptic_l2_norm_nonnegative hnu hFm.
rewrite /elliptic_ball_l2_norm.
move: hle hn0.
case: (elliptic_l2_norm _ _)=> [v| |] //= hv hv0.
rewrite !lee_fin in hv hv0 *.
rewrite (real_power_natural_exponent 2 hv0) in hv.
rewrite mulrA in hv.
have hPs : 0 <= P * sigma by rewrite mulr_ge0 // ltW.
rewrite -sqrtrM //.
have -> : v = Num.sqrt (v ^+ 2) by rewrite sqrtr_sqr ger0_norm.
rewrite ler_sqrt //; exact: mulr_ge0 hPs (ltW hrho).
Qed.
End EllipticDecayBallNorm.
