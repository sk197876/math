(** MK2.tex, lem:H (interior estimate; cf. Federer (1969), 5.2.14,
    p. 552), ll. 2358–2478, conditional on the conclusion of 5.2.14:
    with eps = min(eps_0, c/4) there is Gamma > 0 such that, for a weak
    solution g on U(b, r') of the system with coefficient A and source
    Omega, r < r', tau = r' - r,

    (eq:H:L2)    |Dg|_(oo,B(b,r)) + tau^delta h_delta(Dg | B(b, r))
                   <= Gamma (tau^(-m/2) |Dg|_{b,r'}
                             + tau^delta h_delta(Omega | B(b, r'))),
    (eq:H:concl) |Dg|_(oo,B(b,r)) + tau^delta h_delta(Dg | B(b, r))
                   <= Gamma (tau^(-1) |g|_(oo,U(b,r'))
                             + |Omega|_(oo,B(b,r'))
                             + tau^delta h_delta(Omega | B(b, r'))).

    Formal choices: the hypotheses (ii)–(iv) of lem:H are stated on
    the open ball U(b, r') for g and Omega (g of class 1 with finite
    h_delta(Dg | U(b, r')), Omega of class 0), which is weaker than
    the closed ball of the draft; the coefficient hypotheses are
    strong ellipticity with bound c and norm at most M at every point
    of B(b, r') (W(c, M) gives these by
    [elliptic_legendre_hadamard_equivalence]), with 0 < c <= M; the
    sup of |g| is taken over U(b, r'). The coercivity constant of the
    basic estimate is c/2 (MK2 uses 3c/4); only the dependence of
    Gamma on m, n, delta, c, M and the numbers of 5.2.14 matters. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanBallVolume MeasureUP MeasureRestriction PartialFunctionUP
  PartialFunctionBasic CoveringFamilyUP MetricClosedBalls SymmetricForms
  SymmetricOperatorNorm CurrentMapDifferential RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower RealPowerSuccessor
  HolderConstant EllipticInwardBalls EllipticTestGradient EllipticL2
  EllipticSystemForms FrozenSystemStatements Federer5214Lemmas
  BallL2Comparisons HolderConstantCalculus InnerNormInequalities
  DifferenceQuotientBasics RegularityBasicEstimate RegularityEquationRestrict
  RegularityHolderStep HoStatement HoScaledNormLaws HoInteriorLocal
  HoInteriorEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ho_ereal_linear_bound]: the extended-real form of the
    estimates of MK2 lem:H, l. 2386: a bound G (a x + b y) for all
    finite values x, y of u, v gives the bound G (a u + b v); an
    infinite u or v makes the right side infinite. *)
Lemma ho_ereal_linear_bound (R : realType) (Z u v : \bar R) (G a b : R) :
  0 < G -> 0 < a -> 0 < b -> (0 <= u)%E -> (0 <= v)%E ->
  (forall x y : R, u = x%:E -> v = y%:E ->
    (Z <= (G * (a * x + b * y))%:E)%E) ->
  (Z <= G%:E * (a%:E * u + b%:E * v))%E.
Proof.
move=> hG ha hb; have hGe : (0 < G%:E)%E by rewrite lte_fin.
have hae : (0 < a%:E)%E by rewrite lte_fin.
have hbe : (0 < b%:E)%E by rewrite lte_fin.
case: u=> [x| |] //; case: v=> [y| |] // _ _ hZ.
- by have := hZ x y erefl erefl; rewrite EFinM EFinD !EFinM.
- by rewrite [(b%:E * _)%E]gt0_muley // addey // gt0_muley // leey.
- by rewrite [(a%:E * _)%E]gt0_muley // addye // gt0_muley // leey.
- rewrite [(a%:E * _)%E]gt0_muley // [(b%:E * _)%E]gt0_muley //.
  by rewrite addey // gt0_muley // leey.
Qed.

(** Source for [ho_concl_identity]: the rescaling of the basic
    estimate of Federer 5.2.3, pp. 535–537, in MK2 lem:H, l. 2476:
    with V = alpha(m)^(1/2) tau^(m/2) (1/2)^(m/2), the bound
    (s V + C kappa V / (tau/4)) / (c/2) of |Dg|_{z,tau/4}, divided by
    tau^(m/2), is 2/c alpha(m)^(1/2) (1/2)^(m/2) (s + 4 C kappa/tau). *)
Lemma ho_concl_identity (R : realType) (s sa P k6 C kappa tau c : R) :
  P != 0 -> tau != 0 -> c != 0 ->
  (s * (sa * (P * k6)) + C * (kappa * (sa * (P * k6))) / (tau / 4)) /
    (c / 2) / P =
  2 / c * sa * k6 * (s + 4 * C * (kappa / tau)).
Proof. by move=> hP ht hc; field; rewrite hP ht hc. Qed.

Section HoInteriorBounds.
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
Local Notation NR := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation alpha := (euclidean_unit_ball_volume R m).

(** Source for [ho_interior_constant]: the number Gamma of MK2 lem:H,
    l. 2364: Gamma_c (1 + C2), where Gamma_c is
    [ho_interior_core_constant] and
    C2 = 2/c alpha(m)^(1/2) (1/2)^(m/2) (1 + 4 (c/2)^(1/2) (M+c/2)^(1/2))
    accounts for the basic estimate. *)
Definition ho_interior_constant (c M delta Gamma : R) : R :=
  ho_interior_core_constant m delta Gamma *
    (1 + 2 / c * Num.sqrt alpha * real_power (2 : R)^-1 (m%:R / 2) *
      (1 + 4 * (Num.sqrt (c / 2) * Num.sqrt (M + c / 2)))).

(** Source for [ho_interior_estimate]: MK2 lem:H, ll. 2358–2478, from
    the conclusion of Federer 5.2.14, p. 552, with eps_0, Gamma_0 its
    numbers and eps = min(eps_0, c/4): both estimates (eq:H:L2) and
    (eq:H:concl). *)
Theorem ho_interior_estimate (c M delta eps0 Gamma0 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c <= M -> 0 < delta ->
  exists Gamma : R, 0 < Gamma /\
  forall (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y) (b : T)
      (r r' h : R),
    0 < r -> r < r' ->
    (forall x, B b r' x -> is_strong_ellipticity_bound (A x) c /\
      (symmetric_operator_norm GH.1 NR (A x) <= M%:E)%E) ->
    elliptic_coefficient_holder_bound (B b r') A delta h ->
    real_power r' delta * h <= Num.min eps0 (c / 4) ->
    norm_class GX GY (U b r') g 1%N ->
    (holder_constant (U b r') (D (U b r') g : T -> TH) delta < +oo)%E ->
    norm_class_zero NX NH (U b r') Om ->
    regularity_weak_equation (U b r') A Om g ->
    (@ho_scaled_norm R T TH NH (D (U b r') g) (B b r) (r' - r) delta <=
      Gamma%:E * ((real_power (r' - r) (m%:R / 2))^-1%:E *
          elliptic_ball_l2_norm b r' (Ht (D (U b r') g)) +
        (real_power (r' - r) delta)%:E *
          holder_constant (B b r') (Om : T -> TH) delta))%E /\
    (@ho_scaled_norm R T TH NH (D (U b r') g) (B b r) (r' - r) delta <=
      Gamma%:E * ((r' - r)^-1%:E *
          ereal_sup [set (NY (g x))%:E | x in U b r'] +
        @ho_scaled_norm R T TH NH Om (B b r') (r' - r) delta))%E.
Proof.
move=> h5214 hc hcM hd.
set C := Num.sqrt (c / 2) * Num.sqrt (M + c / 2).
set sa := Num.sqrt alpha.
set k6 := real_power (2 : R)^-1 (m%:R / 2).
set Gc := ho_interior_core_constant m delta Gamma0.
set C2 := 2 / c * sa * k6 * (1 + 4 * C).
have hGc : 0 < Gc := ho_interior_core_constant_gt0 m delta Gamma0.
have hsa : 0 < sa.
  by rewrite sqrtr_gt0; exact: (euclidean_unit_ball_volumeE R m).2.
have hk6 : 0 < k6.
  by apply: real_power_strictly_positive; rewrite invr_gt0 ltr0n.
have hC : 0 <= C by rewrite mulr_ge0 ?sqrtr_ge0.
have hC2 : 0 <= C2.
  rewrite /C2; apply: mulr_ge0.
    rewrite mulr_ge0 ?(ltW hk6) // mulr_ge0 ?(ltW hsa) //.
    by rewrite divr_ge0 ?ler0n // ltW.
  by rewrite addr_ge0 ?ler01 // mulr_ge0 ?ler0n.
exists (ho_interior_constant c M delta Gamma0).
have hGam : ho_interior_constant c M delta Gamma0 = Gc * (1 + C2) by [].
have hGam0 : 0 < Gc * (1 + C2).
  rewrite mulr_gt0 //; apply: lt_le_trans ltr01 _.
  by rewrite lerDl.
have hGle : Gc <= Gc * (1 + C2).
  by rewrite -[X in X <= _]mulr1 ler_wpM2l ?lerDl // ltW.
rewrite hGam; split=> // A Om g b r r' h hr hrr' hEll hHol hEps hg hHolD hOm
  hEq.
set tau := r' - r.
have htau : 0 < tau by rewrite subr_gt0.
set P := real_power tau (m%:R / 2).
set Qd := real_power tau delta.
have hP : 0 < P by exact: real_power_strictly_positive.
have hQd : 0 < Qd by exact: real_power_strictly_positive.
have hEps0 : real_power r' delta * h <= eps0.
  by apply: le_trans hEps _; rewrite ge_min lexx.
have hEps4 : real_power r' delta * h <= c / 4.
  by apply: le_trans hEps _; rewrite ge_min lexx orbT.
have hr' : 0 < r' := lt_trans hr hrr'.
have hrr'B : B b r `<=` B b r' by move=> x hx; exact: le_trans hx (ltW hrr').
have hbU : U b r' b by rewrite /metric_open_ball /= mdistxx.
have hbB : B b r' b by rewrite /metric_closed_ball /= mdistxx ltW.
have hInt t z y : U z t y -> norm_domain_interior NX (U z t) y.
  exact: elliptic_euclidean_ball_interior.
have hDC := elliptic_gradient_hilbert_continuous hg.
have hq4 : tau / 4 <= tau.
  by rewrite ler_pdivrMr ?ltr0n // ler_peMr ?ler1n // ltW.
have hq2 : tau / 2 <= tau.
  by rewrite ler_pdivrMr ?ltr0n // ler_peMr ?ler1n // ltW.
have hq4p : 0 < tau / 4 by rewrite divr_gt0 ?ltr0n.
have hq42 : tau / 4 < tau / 2.
  by rewrite ltr_pM2l // ltf_pV2 ?ltr0n ?posrE // ltr_nat.
have hCore N sigma1 :
    (holder_constant (B b r') (Om : T -> TH) delta <= sigma1%:E)%E ->
    (forall z, B b r z ->
      (elliptic_ball_l2_norm z (tau / 4) (Ht (D (U b r') g)) <= N%:E)%E) ->
    (@ho_scaled_norm R T TH NH (D (U b r') g) (B b r) tau delta <=
      (Gc * (N / P + Qd * sigma1))%:E)%E.
  by move=> hS hN; exact: ho_interior_core h5214 hd hr hrr' hEll hHol hEps0
    hg hHolD hS hEq hN.
split.
  apply: ho_ereal_linear_bound=> //.
  - by rewrite invr_gt0.
  - exact: elliptic_l2_norm_nonnegative
      (measure_restrict_is_measure hm (U b r'))
      (@elliptic_ball_l2_from_class_zero R m H _ hH (U b r')
        (D (U b r') g) b r' (fun x hx => hx) hDC).
  - exact: holder_constant_nonnegative.
  move=> N sigma1 hN hS.
  have hN0 : 0 <= N.
    rewrite -lee_fin -hN; exact: elliptic_l2_norm_nonnegative
      (measure_restrict_is_measure hm (U b r'))
      (@elliptic_ball_l2_from_class_zero R m H _ hH (U b r')
        (D (U b r') g) b r' (fun x hx => hx) hDC).
  have hs10 : 0 <= sigma1.
    by rewrite -lee_fin -hS; exact: holder_constant_nonnegative.
  have hNz z : B b r z ->
      (elliptic_ball_l2_norm z (tau / 4) (Ht (D (U b r') g)) <= N%:E)%E.
    move=> hz; rewrite -hN; apply: elliptic_ball_l2_inclusion.
      exact: ho_open_ball_subset hz hq4.
    exact: (@elliptic_ball_l2_from_class_zero R m H _ hH (U b r')
      (D (U b r') g) b r' (fun x hx => hx) hDC).
  apply: le_trans (hCore N sigma1 _ hNz) _; first by rewrite hS.
  have hNP : 0 <= N / P by rewrite divr_ge0 // ltW.
  have hQs : 0 <= Qd * sigma1 by rewrite mulr_ge0 // ltW.
  rewrite lee_fin [_^-1 * N]mulrC; apply: ler_wpM2r=> //.
  exact: addr_ge0.
rewrite -[X in (_ + X)%E]mul1e.
have hNH0 : forall w : TH, 0 <= NH w.
  by move=> w; exact: inner_norm_nonnegative.
apply: ho_ereal_linear_bound=> //.
- by rewrite invr_gt0.
- apply: (@le_trans _ _ (NY (g b))%:E).
    by rewrite lee_fin inner_norm_nonnegative.
  by apply: ereal_sup_ubound; exists b.
- apply: (@le_trans _ _ (NH (Om b))%:E); first by rewrite lee_fin hNH0.
  exact: (@ho_scaled_norm_ge_value R T TH NH Om (B b r') tau delta b hbB).
move=> kappa s hkappa hs.
have hk x : U b r' x -> NY (g x) <= kappa.
  by move=> hx; rewrite -lee_fin -hkappa; apply: ereal_sup_ubound; exists x.
have [hOmb hOmH] := @ho_scaled_norm_finite R T TH NH Om (B b r') tau delta s b
  hNH0 hbB htau hs.
have hk0 : 0 <= kappa := le_trans (inner_norm_nonnegative _ _) (hk b hbU).
have hs0 : 0 <= s := le_trans (hNH0 _) (hOmb b hbB).
set V := Num.sqrt (alpha * (tau / 2) ^+ m).
set L0 := (s * V + C * (kappa * V) / (tau / 4)) / (c / 2).
have hNz z : B b r z ->
    (elliptic_ball_l2_norm z (tau / 4) (Ht (D (U b r') g)) <= L0%:E)%E.
  move=> hz.
  have hsubz := ho_open_ball_subset hz hq2.
  have hBz := ho_closed_ball_subset hz hq2.
  have hg1 : norm_class GX GY (U z (tau / 2)) g 1%N.
    exact: norm_class_one_open_subset hg hsubz (@hInt _ z).
  have hOm1 := ho_class_zero_open_subset hOm hsubz (@hInt _ z).
  have hkz x : U z (tau / 2) x -> NY (g x) <= kappa.
    by move=> hx; exact: hk (hsubz x hx).
  have hsz x : U z (tau / 2) x -> NH (Om x) <= s.
    by move=> hx; apply: hOmb; apply: hBz; exact: ltW.
  have [hEz hMz] := hEll z (hrr'B z hz).
  have [hh0 hhA] := hHol.
  have hHz : elliptic_coefficient_holder_bound (B z (tau / 2)) A delta h.
    by split=> // x y hx hy; apply: hhA; exact: hBz.
  have hSm : real_power (tau / 2) delta * h <= c / 2.
    apply: le_trans (_ : real_power r' delta * h <= _).
      apply: ler_wpM2r=> //; apply: real_power_monotone=> //.
        by rewrite divr_ge0 ?ler0n // ltW.
      by apply: le_trans hq2 _; rewrite /tau lerBlDr lerDl ltW.
    apply: le_trans hEps4 _.
    by rewrite ler_pM2l // lef_pV2 ?posrE ?ltr0n // ler_nat.
  have hEqz := (regularity_ball_weak_equation A Om g z (tau / 2)).1
    (regularity_weak_equation_restrict hsubz (@hInt _ z) (@hInt _ b) hg hEq).
  have [L [hL hLb]] := regularity_ball_basic_estimate hq4p hq42 hc hcM hd hg1
    hk0 hkz hs0 hOm1 hsz hEz hMz hHz hSm hEqz.
  have hd42 : tau / 2 - tau / 4 = tau / 4 by field.
  rewrite hd42 -/V -/C in hLb.
  have hLL0 : L <= L0 by rewrite /L0 ler_pdivlMr ?divr_gt0 ?ltr0n // mulrC.
  apply: (@ho_l2_le_of_le R m k _ (D (U z (tau / 2)) g)).
  - exact: (@elliptic_ball_l2_from_class_zero R m H _ hH (U b r')
      (D (U b r') g) z (tau / 4) (fun x hx => hsubz x (lt_trans hx hq42))
      hDC).
  - exact: (@elliptic_ball_l2_from_class_zero R m H _ hH (U z (tau / 2))
      (D (U z (tau / 2)) g) z (tau / 4) (fun x hx => lt_trans hx hq42)
      (elliptic_gradient_hilbert_continuous hg1)).
  - move=> x hx; rewrite (current_map_differential_open_subset hg hsubz
      (hInt _ z x (lt_trans hx hq42))).
    exact: lexx.
  by rewrite hL lee_fin.
have hS' : (holder_constant (B b r') (Om : T -> TH) delta <= (s / Qd)%:E)%E.
  exact: hOmH.
apply: le_trans (hCore L0 (s / Qd) hS' hNz) _.
rewrite lee_fin.
have hV : V = sa * (P * k6).
  by rewrite /V elliptic_ball_root_volume ?divr_gt0 ?ltr0n //
    ho_power_scale ?ltW ?ltr0n.
have hQs : Qd * (s / Qd) = s by rewrite mulrC divfK // gt_eqF.
have hL0P : L0 / P = 2 / c * sa * k6 * (s + 4 * C * (kappa / tau)).
  rewrite /L0 hV; apply: ho_concl_identity; rewrite gt_eqF //.
rewrite hQs hL0P.
set w := s + kappa / tau.
have hw : tau^-1 * kappa + 1 * s = w by rewrite /w; ring.
rewrite hw.
have hkt : 0 <= kappa / tau by rewrite divr_ge0 // ltW.
have h4 : s + 4 * C * (kappa / tau) <= (1 + 4 * C) * w.
  rewrite -subr_ge0 (_ : _ - _ = 4 * C * s + kappa / tau); last first.
    by rewrite /w; ring.
  by rewrite addr_ge0 // !mulr_ge0 ?ler0n.
have hc0 : 0 <= 2 / c * sa * k6.
  rewrite mulr_ge0 ?(ltW hk6) // mulr_ge0 ?(ltW hsa) //.
  by rewrite divr_ge0 ?ler0n // ltW.
apply: le_trans (_ : Gc * (C2 * w + w) <= _).
  apply: ler_wpM2l; first exact: ltW.
  apply: lerD; last by rewrite /w lerDl.
  by apply: le_trans (ler_wpM2l hc0 h4) _; rewrite /C2 mulrA.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

End HoInteriorBounds.
