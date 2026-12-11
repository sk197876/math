(** Federer (1969), 5.2.15, p. 558, the inductive step, for a general
    linear system on a ball: from the system

      int <D theta (.) D g, A> = int D theta . Omega
        for theta in D[U(b, rho), R^(n-m)],

    with g of class 1 on U(b, rho) and D g satisfying a Hölder
    condition, with A and Omega of class 1 in the direction e_i and
    their partial derivatives D_i A, D_i Omega bounded and satisfying
    Hölder conditions, and with the hypotheses of 5.2.14 on U(b, R1),
    the partial derivative D_i g is of class 1 on U(b, r) and its
    differential satisfies a Hölder condition with an explicit constant.
    The proof is Federer's: the difference quotients
    g_nu = nu [g(. + nu^-1 e_i) - g] solve the systems of
    RegularityLinearQuotient.v on U(b, R1), R1 = rho - d, with the
    source zeta_nu - eta_nu bounded by o1 + a1 g0 and with Hölder
    constant o2 + a2 g0 + a1 g1 (RegularityLinearBounds.v), they are
    bounded by g0 and converge uniformly to D_i g; the basic estimate
    of 5.2.3, the estimate 5.2.14 and the closure lemma 5.2.2 then
    apply through [regularity_difference_quotient_limit]. The step
    nu^-1, nu > 1/d, is replaced by t_n = d / (n + 2). The Hölder
    constant obtained is [regularity_step_bound] with kappa = g0,
    sigma_0 = o1 + a1 g0, sigma_1 = o2 + a2 g0 + a1 g1; these are the
    bounds eq:tower:nu-bounds of the draft MK2 (proof of the lemma
    lem:ho:tower). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts NormDifferentialUP NormClassOneUP NormRegularity
  CoveringFamilyUP MetricClosedBalls SymmetricForms SymmetricOperatorNorm
  CurrentMapDifferential RealPower HolderConstant HolderConstantCalculus
  EllipticInwardBalls EllipticSystemForms EllipticTestGradient
  FrozenSystemStatements EllipticDistributionLimitUP RegularityStatement
  DifferenceQuotientBasics RegularityEquationRestrict RegularityHolderStep
  DifferenceQuotientRegularity RegularityVectorWeakLimit RegularityQ2Tools
  CoordinateProjection RegularityLinearQuotient RegularityLinearBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityLinearLocal.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation efv := (@elliptic_form_value R H).

(** Source for [regularity_linear_step_size]: the steps
    t_n = d / (n + 2) satisfy 0 < t_n < d; they replace nu^-1,
    nu > 1/d, of Federer 5.2.15, p. 558. *)
Lemma regularity_linear_step_size (d : R) (n : nat) :
  0 < d -> 0 < d / (n%:R + 2) /\ d / (n%:R + 2) < d.
Proof.
move=> hd; have hn : (0 : R) <= n%:R := ler0n _ _.
have h2 : (1 : R) < n%:R + 2 by lra.
have h0 : (0 : R) < n%:R + 2 by lra.
split; first by rewrite divr_gt0.
by rewrite ltr_pdivrMr // ltr_pMr.
Qed.

(** Source for [regularity_linear_power_root]: for 0 < delta and
    0 < a there is tau > 0 with tau^delta = a, Federer 2.4.12, p. 86;
    used for the uniform convergence of the difference quotients in
    5.2.15, p. 557. *)
Lemma regularity_linear_power_root (delta a : R) :
  0 < delta -> 0 < a -> exists tau, 0 < tau /\ real_power tau delta = a.
Proof.
move=> hd ha; exists (real_power a delta^-1); split.
  exact: real_power_strictly_positive.
rewrite real_power_positive_iterate ?invr_gt0 ?(ltW ha) //.
by rewrite mulVf ?gt_eqF // real_power_one_exponent // ltW.
Qed.

Let basis_norm (i : 'I_m) : NX (e i) = 1.
Proof.
apply: (inner_norm_value _ ler01); rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

(** Source for [regularity_linear_local_step]: Federer 5.2.15, p. 558,
    with 5.2.2, p. 533, 5.2.3, pp. 535–537, and 5.2.14, p. 552: the
    partial derivative D_i g of a solution g of the linear system on
    U(b, rho) is of class 1 on U(b, r), its differential satisfies a
    Hölder condition with the constant [regularity_step_bound] for
    kappa = g0, sigma_0 = o1 + a1 g0 and sigma_1 = o2 + a2 g0 + a1 g1,
    and the differentials of the difference quotients converge to it
    uniformly on the compact subsets of U(b, r). The partial
    derivatives D_i A and D_i Omega are given as fields dA and dOm;
    5.2.14 enters through its conclusion for c, M, delta, eps, Gamma. *)
Theorem regularity_linear_local_step (c M delta eps Gamma : R)
    (A dA : X -> S_m H R^o 2) (Om dOm : X -> H) (g : X -> Y) (i : 'I_m)
    (b : T) (r R0 R1 rho h a1 a2 o1 o2 g0 g1 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps Gamma ->
  0 < r -> r < R0 -> R0 < R1 -> R1 < rho ->
  0 < c -> c <= M -> 0 < delta -> delta <= 1 ->
  (forall tau sigma : H, exists L : X -> Hom X R^o,
    is_norm_class_one_field NX NS (Bo b rho)
      (fun y => (efv (A y) tau sigma : R^o)) L /\
    forall x, Bo b rho x -> L x (e i) = efv (dA x) tau sigma) ->
  0 <= a1 ->
  (forall x, Bo b rho x ->
    (symmetric_operator_norm GH.1 NS (dA x) <= a1%:E)%E) ->
  elliptic_coefficient_holder_bound (Bo b rho) dA delta a2 ->
  (exists L : X -> Hom X H,
    is_norm_class_one_field NX NH (Bo b rho) Om L /\
    forall x, Bo b rho x -> L x (e i) = dOm x) ->
  0 <= o1 -> (forall x, Bo b rho x -> NH (dOm x) <= o1) ->
  is_holder_bound (Bo b rho) (dOm : T -> TH) delta o2 ->
  norm_class GX GY (Bo b rho) g 1%N ->
  0 <= g0 -> (forall x, Bo b rho x -> NH (D (Bo b rho) g x) <= g0) ->
  is_holder_bound (Bo b rho) (D (Bo b rho) g : T -> TH) delta g1 ->
  is_strong_ellipticity_bound (A b) c ->
  (symmetric_operator_norm GH.1 NS (A b) <= M%:E)%E ->
  elliptic_coefficient_holder_bound (Bc b R1) A delta h ->
  real_power R1 delta * h <= c / 2 -> real_power R1 delta * h <= eps ->
  regularity_weak_equation (Bo b rho) A Om g ->
  norm_class GX GY (Bo b r) (fun x => D (Bo b rho) g x (e i)) 1%N /\
  is_holder_bound (Bo b r)
    (D (Bo b r) (fun x => D (Bo b rho) g x (e i)) : T -> TH) delta
    (@regularity_step_bound R m c M Gamma delta r R0 R1 g0 (o1 + a1 * g0)
      (o2 + (a2 * g0 + a1 * g1))) /\
  elliptic_compact_uniform_limit_on (Bo b r)
    (fun n => (D (Bo b r) (difference_quotient g i
      ((rho - R1) / (n%:R + 2))) : T -> TH))
    (D (Bo b r) (fun x => D (Bo b rho) g x (e i)) : T -> TH).
Proof.
move=> h5214 hr hrR0 hR01 hR1rho hc hcM hd0 hd1 hAd ha1 hdA1 hdA2 hOd ho1
  hdO1 hdO2 hg hg0 hgb hg1 hAb hAM hAh hsc heps hEq.
pose d := rho - R1.
have hd : 0 < d by rewrite /d subr_gt0.
have hR1 : rho - d = R1 by rewrite /d opprB addrC subrK.
pose tn n := d / (n%:R + 2).
have hstep n : 0 < tn n /\ tn n < d := regularity_linear_step_size n hd.
have hInt (s : R) y : Bo b s y -> norm_domain_interior NX (Bo b s) y.
  exact: elliptic_euclidean_ball_interior.
have hseg t x : 0 < t -> t < d -> Bo b R1 x ->
    forall s, 0 <= s <= 1 -> Bo b rho (x + s *: (t *: e i)).
  move=> ht htd hx s /andP [hs0 hs1]; rewrite scalerA.
  apply: (metric_open_ball_coordinate_shift (d := d)).
  - exact: mulr_ge0 hs0 (ltW ht).
  - apply: le_trans (ltW htd); rewrite -[X in _ <= X]mul1r.
    by apply: ler_wpM2r=> //; exact: ltW ht.
  - by rewrite hR1.
have [ha20 _] := hdA2.
have [ho20 _] := hdO2.
have [hg10 _] := hg1.
set sigma0 := o1 + a1 * g0.
set sigma1 := o2 + (a2 * g0 + a1 * g1).
have hs0 : 0 <= sigma0 by apply: addr_ge0=> //; exact: mulr_ge0.
have hs1 : 0 <= sigma1.
  by apply: addr_ge0=> //; apply: addr_ge0; exact: mulr_ge0.
pose S n x := regularity_linear_zeta Om i (tn n) x -
  regularity_linear_eta A (Bo b rho) g i (tn n) x.
have hSb n x : Bo b R1 x -> NH (S n x) <= sigma0.
  move=> hx; have [ht htd] := hstep n.
  have hsx := hseg _ _ ht htd hx.
  apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normN; apply: lerD.
    exact: (regularity_linear_zeta_bound hOd ho1 hdO1 ht hsx).
  exact: (regularity_linear_eta_bound hAd ha1 hdA1 hg0 hgb ht hsx).
have hSh n : is_holder_bound (Bo b R1) (S n : T -> TH) delta sigma1.
  split=> // x y hx hy; have [ht htd] := hstep n.
  have hsx := hseg _ _ ht htd hx; have hsy := hseg _ _ ht htd hy.
  rewrite !inner_metric_distanceE /S regularity_linear_regroup.
  apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normN mulrDl; apply: lerD.
    exact: (regularity_linear_zeta_holder hOd hdO2 ht hsx hsy).
  exact: (regularity_linear_eta_holder hAd ha1 hdA1 hdA2 hg0 hgb hg1 ht hsx
    hsy).
(* The hypotheses of the passage to the limit. *)
have hgc n : norm_class GX GY (Bo b R1) (difference_quotient g i (tn n)) 1%N.
  have [ht htd] := hstep n.
  by have := difference_quotient_class_one i ht (ltW htd) hg; rewrite hR1.
have hgh n : (holder_constant (Bo b R1)
    (D (Bo b R1) (difference_quotient g i (tn n)) : T -> TH) delta < +oo)%E.
  have [ht htd] := hstep n.
  have hB := difference_quotient_holder_bound i ht (ltW htd) hg hg1
    (S := Bo b (rho - d)) (fun x hx => hx).
  rewrite hR1 in hB.
  exact: le_lt_trans (holder_constant_least_finite hB) (ltry _).
have hgb' n x : Bo b R1 x -> NY (difference_quotient g i (tn n) x) <= g0.
  move=> hx; have [ht htd] := hstep n.
  have hsx := hseg _ _ ht htd hx.
  exact: (regularity_linear_quotient_bound hg hg0 hgb ht hsx).
have hSc n : norm_class_zero NX NH (Bo b R1) (S n).
  apply: holder_constant_class_zero (@hInt R1) hd0 _.
  exact: le_lt_trans (holder_constant_least_finite (hSh n)) (ltry _).
have hSH n : (holder_constant (Bc b R0) (S n : T -> TH) delta <=
    sigma1%:E)%E.
  apply: holder_constant_least_finite; split=> // x y hx hy.
  have hsub z : Bc b R0 z -> Bo b R1 z.
    by rewrite /metric_closed_ball /metric_open_ball /= => hz;
      exact: le_lt_trans hz hR01.
  have [_ hh] := hSh n.
  exact: hh x y (hsub x hx) (hsub y hy).
have hAc tau sigma : norm_class_zero NX NS (Bo b rho)
    (fun y => (efv (A y) tau sigma : R^o)).
  by have [L [hL _]] := hAd tau sigma; exact: norm_class_one_zero hL.
have hOc : norm_class_zero NX NH (Bo b rho) Om.
  by have [L [hL _]] := hOd; exact: norm_class_one_zero hL.
have hEqn n : regularity_weak_equation (Bo b R1) A (S n)
    (difference_quotient g i (tn n)).
  have [ht htd] := hstep n.
  have hE := regularity_linear_difference_quotient_equation i hAc hOc hg hEq
    ht htd.
  by rewrite hR1 in hE.
(* The limit w = D_i g. *)
pose w x := D (Bo b rho) g x (e i).
have hrrho : r < rho by apply: lt_trans hR1rho; exact: lt_trans hrR0 hR01.
have hwc : norm_class_zero NX NY (Bo b r) w.
  apply: holder_constant_class_zero (@hInt r) hd0 _.
  apply: le_lt_trans (holder_constant_least_finite (c := g1) _) (ltry _).
  split=> // x y hx hy; rewrite !inner_metric_distanceE.
  rewrite /w -regularity_hom_subE.
  apply: le_trans (hilbert_hom_apply_bound _ _) _.
  rewrite basis_norm mulr1.
  have hxU : Bo b rho x by exact: lt_trans hx hrrho.
  have hyU : Bo b rho y by exact: lt_trans hy hrrho.
  by have := hg1.2 x y hxU hyU; rewrite !inner_metric_distanceE.
have hlim : forall e0, 0 < e0 -> exists N, forall n, (N <= n)%N ->
    forall x, Bo b r x ->
      NY (difference_quotient g i (tn n) x - w x) < e0.
  move=> e0 he0.
  have hF1 : 0 < g1 + 1 by rewrite ltr_wpDl.
  have [tau [htau htaud]] := regularity_linear_power_root hd0
    (divr_gt0 he0 hF1).
  have [N hN] : exists N : nat, d / tau < N%:R.
    by exists (Num.Def.archi_bound (d / tau)); exact: archi_boundP
      (ltW (divr_gt0 hd htau)).
  exists N=> n hn x hx; have [ht htd] := hstep n.
  have hxd : Bo b (rho - d) x.
    by rewrite hR1; exact: lt_trans hx (lt_trans hrR0 hR01).
  have hu := difference_quotient_uniform i ht (ltW htd) hd0 hg hg1 hxd.
  apply: le_lt_trans hu _.
  have htt : tn n < tau.
    have hn2 : (0 : R) < n%:R + 2.
      by have h0 := ler0n R n; lra.
    rewrite /tn ltr_pdivrMr //.
    rewrite ltr_pdivrMr // in hN.
    have hNn : (N%:R : R) <= n%:R by rewrite ler_nat.
    have hNt := ler_wpM2r (ltW htau) hNn.
    rewrite mulrDr; move: hN hNt htau; set u := N%:R; set v := n%:R.
    by move=> hN hNt htau; lra.
  have hp := real_power_strict_monotone (ltW ht) htt hd0.
  rewrite htaud in hp.
  apply: le_lt_trans (ler_wpM2l hg10 (ltW hp)) _.
  rewrite mulrA ltr_pdivrMr //.
  by rewrite mulrDr mulr1 [g1 * e0]mulrC ltrDl.
exact: (@regularity_difference_quotient_limit R m k c M delta eps Gamma
  (fun _ => A) S (fun n => difference_quotient g i (tn n)) w b r R0 R1 h g0
  sigma0 sigma1 h5214 hr hrR0 hR01 hc hcM hd0 hd1 hg0 hs0 hgc hgh hgb' hSc
  hSb hSH (fun _ => hAb) (fun _ => hAM) (fun _ => hAh) hsc heps hEqn hwc
  hlim).
Qed.
End RegularityLinearLocal.
