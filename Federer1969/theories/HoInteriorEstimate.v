(** MK2.tex, lem:H, ll. 2358–2468, with Federer (1969), 5.2.14,
    p. 552: the core of the interior estimate. For a weak solution g
    on U(b, r') whose coefficient satisfies the hypotheses of 5.2.14
    with r'^delta h <= eps, an upper bound N of the square norms
    |Dg|_{z,tau/4} at the points z of B(b, r), tau = r' - r, gives

      |Dg|_(oo,B(b,r)) + tau^delta h_delta(Dg | B(b, r))
        <= Gamma (tau^(-m/2) N + tau^delta h_delta(S | B(b, r'))),

    with Gamma depending only on m, delta and the number of 5.2.14.
    The proof applies [ho_point_holder] on the balls U(z, tau/4) and
    patches near and far pairs with [ho_holder_patch] (MK2
    (eq:H:local), (eq:H:patch2)). The two estimates of lem:H are
    derived in HoInteriorBounds.v. *)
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
  HolderConstantCalculus InnerNormInequalities RegularityEquationRestrict
  RegularityHolderStep HoStatement HoScaledNormLaws HoInteriorLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ho_power_scale]: Federer 2.4.13, p. 88:
    (t / j)^p = t^p (1 / j)^p for t >= 0 and j > 0. *)
Lemma ho_power_scale (R : realType) (t j p : R) :
  0 <= t -> 0 < j -> real_power (t / j) p = real_power t p * real_power j^-1 p.
Proof. by move=> ht hj; rewrite real_power_product // invr_ge0 ltW. Qed.

(** Source for [ho_core_identity_beta]: the rescaling of the bound of
    5.2.14, p. 552, in MK2 lem:H, (eq:H:local), l. 2443. *)
Lemma ho_core_identity_beta (R : realType) (Qd G0 N P k1 k2 s : R) :
  P != 0 -> Qd != 0 -> k1 != 0 ->
  Qd * (G0 * (N + P * Qd * k2 * s) / (P * Qd * k1)) =
  G0 / k1 * (N / P + k2 * (Qd * s)).
Proof. by move=> hP hQ hk; field; rewrite hP hQ hk. Qed.

(** Source for [ho_core_identity_sup]: the rescaling of the pointwise
    bound in MK2 lem:H, l. 2434. *)
Lemma ho_core_identity_sup (R : realType) (sa P k4 N Qd k3 b : R) :
  sa != 0 -> P != 0 -> k4 != 0 ->
  N / (sa * (P * k4)) + Qd * k3 * b = (sa * k4)^-1 * (N / P) + k3 * (Qd * b).
Proof. by move=> hs hP hk; field; rewrite hs hP hk. Qed.

(** Source for [ho_core_identity_patch]: the rescaling of the far
    pairs in MK2 lem:H, (eq:H:patch2), l. 2455. *)
Lemma ho_core_identity_patch (R : realType) (Qd k5 s0 : R) :
  Qd != 0 -> k5 != 0 -> Qd * (2 * s0 / (Qd * k5)) = s0 * (2 / k5).
Proof. by move=> hQ hk; field; rewrite hQ hk. Qed.

Section HoInteriorEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation alpha := (euclidean_unit_ball_volume R m).

(** Source for [ho_interior_core_constant]: the constant of
    [ho_interior_core] (MK2 lem:H, l. 2364), with k1 = (1/8)^p,
    k2 = (1/4)^p, k3 = (1/4)^delta, k4 = (1/8)^(m/2),
    k5 = (1/8)^delta, p = m/2 + delta, G0 = max(Gamma, 0) and
    Cs = 1 / (alpha(m)^(1/2) k4) + k3 G0 (1 + k2) / k1. *)
Definition ho_interior_core_constant (delta Gamma : R) : R :=
  let p := m%:R / 2 + delta in
  let k1 := real_power (8 : R)^-1 p in
  let k2 := real_power (4 : R)^-1 p in
  let k3 := real_power (4 : R)^-1 delta in
  let k4 := real_power (8 : R)^-1 (m%:R / 2) in
  let k5 := real_power (8 : R)^-1 delta in
  let G0 := Num.max Gamma 0 in
  let Cs := (Num.sqrt alpha * k4)^-1 + k3 * (G0 * (1 + k2) / k1) in
  Cs * (1 + 2 / k5) + G0 * (1 + k2) / k1.

(** Source for [ho_interior_core_constant_gt0]: the constant of
    MK2 lem:H is positive. *)
Lemma ho_interior_core_constant_gt0 (delta Gamma : R) :
  0 < ho_interior_core_constant delta Gamma.
Proof.
rewrite /ho_interior_core_constant /=.
set p := m%:R / 2 + delta.
have hp x q : 0 < x -> 0 < real_power x q.
  by move=> hx; exact: real_power_strictly_positive.
have h8 : 0 < (8 : R)^-1 by rewrite invr_gt0 ltr0n.
have h4 : 0 < (4 : R)^-1 by rewrite invr_gt0 ltr0n.
have hG0 : 0 <= Num.max Gamma 0 by rewrite le_max lexx orbT.
have ha : 0 < Num.sqrt alpha.
  by rewrite sqrtr_gt0; exact: (euclidean_unit_ball_volumeE R m).2.
set K := Num.max Gamma 0 * (1 + real_power 4^-1 p) / real_power 8^-1 p.
have hK : 0 <= K.
  by rewrite /K divr_ge0 ?mulr_ge0 ?addr_ge0 ?ler01 // ltW // hp.
set C0 := (Num.sqrt alpha * real_power 8^-1 (m%:R / 2))^-1.
have hC0 : 0 < C0 by rewrite /C0 invr_gt0 mulr_gt0 // hp.
have hCs : 0 < C0 + real_power 4^-1 delta * K.
  apply: lt_le_trans hC0 _.
  by rewrite lerDl mulr_ge0 // real_power_nonnegative.
have hk5 : 0 < 1 + 2 / real_power 8^-1 delta.
  by rewrite addr_gt0 ?ltr01 // divr_gt0 ?ltr0n // hp.
apply: lt_le_trans (mulr_gt0 hCs hk5) _.
by rewrite lerDl.
Qed.

(** Source for [ho_interior_core]: MK2 lem:H, (eq:H:local) and
    (eq:H:patch2), ll. 2423–2468, with Federer 5.2.14, p. 552, on the
    balls U(z, tau/4), z in B(b, r): an upper bound N of
    |Dg|_{z,tau/4} for z in B(b, r) and h_delta(S | B(b, r')) <= sigma1
    give the bound Gamma (tau^(-m/2) N + tau^delta sigma1) of the
    scaled norm of Dg on B(b, r) with weight tau = r' - r. *)
Theorem ho_interior_core (c M delta eps Gamma : R) (A : X -> S_m H R^o 2)
    (S : X -> H) (g : X -> Y) (b : T) (r r' h N sigma1 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps Gamma -> 0 < delta ->
  0 < r -> r < r' ->
  (forall x, B b r' x -> is_strong_ellipticity_bound (A x) c /\
    (symmetric_operator_norm GH.1 NR (A x) <= M%:E)%E) ->
  elliptic_coefficient_holder_bound (B b r') A delta h ->
  real_power r' delta * h <= eps ->
  norm_class GX GY (U b r') g 1%N ->
  (holder_constant (U b r') (D (U b r') g : T -> TH) delta < +oo)%E ->
  (holder_constant (B b r') (S : T -> TH) delta <= sigma1%:E)%E ->
  regularity_weak_equation (U b r') A S g ->
  (forall z, B b r z ->
    (elliptic_ball_l2_norm z ((r' - r) / 4) (Ht (D (U b r') g)) <=
      N%:E)%E) ->
  (@ho_scaled_norm R T TH NH (D (U b r') g) (B b r) (r' - r) delta <=
    (ho_interior_core_constant delta Gamma *
      (N / real_power (r' - r) (m%:R / 2) +
        real_power (r' - r) delta * sigma1))%:E)%E.
Proof.
move=> h5214 hd hr hrr' hEll hHol hEps hg hHolD hSH hEq hN.
set tau := r' - r.
have htau : 0 < tau by rewrite subr_gt0.
set rho := tau / 4.
have hrho : 0 < rho by rewrite divr_gt0 ?ltr0n.
have hrhot : rho <= tau by rewrite ler_pdivrMr ?ltr0n // ler_peMr ?ler1n // ltW.
have hrhor' : rho <= r'.
  apply: le_trans hrhot _; rewrite /tau lerBlDr lerDl; exact: ltW.
have hWint y : U b r' y -> norm_domain_interior NX (U b r') y.
  exact: elliptic_euclidean_ball_interior.
have hrr'B : B b r `<=` B b r' by move=> x hx; exact: le_trans hx (ltW hrr').
have [hh0 hhA] := hHol.
(* the numbers N and sigma1 are nonnegative *)
have hbB : B b r b by rewrite /metric_closed_ball /= mdistxx ltW.
have hN0 : 0 <= N.
  have hn := measure_restrict_is_measure
    (euclidean_lebesgue_is_measure R m) (U b rho).
  have hDC := elliptic_gradient_hilbert_continuous hg.
  have hM := @elliptic_ball_l2_from_class_zero R m H _ hH (U b r')
    (D (U b r') g) b rho (ho_open_ball_subset hbB hrhot) hDC.
  have h0 := elliptic_l2_norm_nonnegative hn hM.
  by rewrite -lee_fin; exact: le_trans h0 (hN b hbB).
have hs10 : 0 <= sigma1.
  by rewrite -lee_fin; exact: le_trans (holder_constant_nonnegative _ _ _) hSH.
(* the local estimates at the points of B(b, r) *)
set p := m%:R / 2 + delta.
set beta := Num.max Gamma 0 * (N + real_power rho p * sigma1) /
  real_power (rho / 2) p.
set s0 := N / Num.sqrt (alpha * (rho / 2) ^+ m) + real_power rho delta * beta.
have hLoc z : B b r z ->
    (holder_constant (B z (rho / 2)) (D (U b r') g : T -> TH) delta <=
      beta%:E)%E /\
    forall y, B z (rho / 2) y -> NH (D (U b r') g y) <= s0.
  move=> hz.
  have hsub := ho_open_ball_subset hz hrhot.
  have hBsub := ho_closed_ball_subset hz hrhot.
  have [hEz hMz] := hEll z (hrr'B z hz).
  have hSz : (holder_constant (B z rho) (S : T -> TH) delta <= sigma1%:E)%E.
    exact: le_trans (holder_constant_subset _ _ hBsub) hSH.
  have hHz : elliptic_coefficient_holder_bound (B z rho) A delta h.
    by split=> // x y hx hy; apply: hhA; exact: hBsub.
  have hEz' : real_power rho delta * h <= eps.
    apply: le_trans hEps; apply: ler_wpM2r=> //.
    exact: real_power_monotone (ltW hrho) hrhor' hd.
  exact: ho_point_holder h5214 hrho hd hsub hWint hg hHolD hSz hEz hMz hHz
    hEz' hEq (hN z hz).
have hbeta0 : 0 <= beta.
  rewrite /beta divr_ge0 ?mulr_ge0 ?le_max ?lexx ?orbT ?addr_ge0 //;
    by rewrite ?mulr_ge0 // real_power_nonnegative.
have hs00 : 0 <= s0.
  apply: addr_ge0; first by rewrite divr_ge0 ?sqrtr_ge0.
  by rewrite mulr_ge0 // real_power_nonnegative.
(* the patching *)
have hr2 : 0 < rho / 2 by rewrite divr_gt0 ?ltr0n.
have hCentre z : B z (rho / 2) z.
  by rewrite /metric_closed_ball /= mdistxx ltW.
have hPatch : (holder_constant (B b r) (D (U b r') g : T -> TH) delta <=
    (beta + 2 * s0 / real_power (rho / 2) delta)%:E)%E.
  apply: ho_holder_patch hr2 hd hbeta0 _ _ _.
  - by rewrite mulr_ge0.
  - move=> x y hx hy hxy.
    have [_ hxB] := holder_constant_finite_bound (hLoc x hx).1.
    exact: hxB (hCentre x) hxy.
  - move=> x y hx hy.
    rewrite inner_metric_distanceE.
    apply: le_trans (inner_norm_triangle hH _ _) _.
    rewrite inner_normN (_ : 2 * s0 = s0 + s0); last by ring.
    by apply: lerD; [exact: (hLoc x hx).2 | exact: (hLoc y hy).2].
have hSup x : B b r x -> NH (D (U b r') g x) <= s0.
  by move=> hx; exact: (hLoc x hx).2 _ (hCentre x).
apply: le_trans (@ho_scaled_norm_bound R T TH NH _ _ tau delta _ _ hSup
  hPatch) _.
rewrite lee_fin.
(* the algebra of the constants *)
set P := real_power tau (m%:R / 2).
set Qd := real_power tau delta.
have hP : 0 < P by exact: real_power_strictly_positive.
have hQd : 0 < Qd by exact: real_power_strictly_positive.
have hpp : real_power tau p = P * Qd.
  by rewrite /p real_power_add_exponents_positive.
have h8 : rho / 2 = tau / 8 by rewrite /rho; field.
set k1 := real_power (8 : R)^-1 p.
set k2 := real_power (4 : R)^-1 p.
set k3 := real_power (4 : R)^-1 delta.
set k4 := real_power (8 : R)^-1 (m%:R / 2).
set k5 := real_power (8 : R)^-1 delta.
have hk q (j : R) : 0 < j -> 0 < real_power j^-1 q.
  by move=> hj; apply: real_power_strictly_positive; rewrite invr_gt0.
have hk1 : 0 < k1 by apply: hk; rewrite ltr0n.
have hk2 : 0 < k2 by apply: hk; rewrite ltr0n.
have hk3 : 0 < k3 by apply: hk; rewrite ltr0n.
have hk4 : 0 < k4 by apply: hk; rewrite ltr0n.
have hk5 : 0 < k5 by apply: hk; rewrite ltr0n.
have hsa : 0 < Num.sqrt alpha.
  by rewrite sqrtr_gt0; exact: (euclidean_unit_ball_volumeE R m).2.
have he1 : real_power (rho / 2) p = P * Qd * k1.
  by rewrite h8 ho_power_scale ?ltW ?ltr0n // hpp.
have he2 : real_power rho p = P * Qd * k2.
  by rewrite /rho ho_power_scale ?ltW ?ltr0n // hpp.
have he3 : real_power rho delta = Qd * k3.
  by rewrite /rho ho_power_scale ?ltW ?ltr0n.
have he4 : Num.sqrt (alpha * (rho / 2) ^+ m) = Num.sqrt alpha * (P * k4).
  by rewrite elliptic_ball_root_volume // h8 ho_power_scale ?ltW ?ltr0n.
have he5 : real_power (rho / 2) delta = Qd * k5.
  by rewrite h8 ho_power_scale ?ltW ?ltr0n.
set a := N / P.
set bb := Qd * sigma1.
have ha0 : 0 <= a by rewrite divr_ge0 // ltW.
have hbb0 : 0 <= bb by rewrite mulr_ge0 // ltW.
set G0 := Num.max Gamma 0.
have hG0 : 0 <= G0 by rewrite le_max lexx orbT.
have hQb : Qd * beta = G0 / k1 * (a + k2 * bb).
  rewrite /beta he1 he2.
  by apply: ho_core_identity_beta; rewrite gt_eqF.
have hs0E : s0 = (Num.sqrt alpha * k4)^-1 * a + k3 * (Qd * beta).
  rewrite {1}/s0 he4 he3.
  by apply: ho_core_identity_sup; rewrite gt_eqF.
have hQs : Qd * (beta + 2 * s0 / real_power (rho / 2) delta) =
    Qd * beta + s0 * (2 / k5).
  rewrite he5 mulrDr; congr (_ + _).
  by apply: ho_core_identity_patch; rewrite gt_eqF.
rewrite hQs.
set K := G0 * (1 + k2) / k1.
set Cs := (Num.sqrt alpha * k4)^-1 + k3 * K.
have hab : a + k2 * bb <= (1 + k2) * (a + bb).
  rewrite -subr_ge0 (_ : _ - _ = bb + k2 * a); last by ring.
  by rewrite addr_ge0 // mulr_ge0 // ltW.
have hQb' : Qd * beta <= K * (a + bb).
  rewrite hQb (_ : K * (a + bb) = G0 / k1 * ((1 + k2) * (a + bb))); last first.
    by rewrite /K; ring.
  by apply: ler_wpM2l=> //; rewrite divr_ge0 // ltW.
have hs0' : s0 <= Cs * (a + bb).
  rewrite hs0E (_ : Cs * (a + bb) =
    (Num.sqrt alpha * k4)^-1 * (a + bb) + k3 * (K * (a + bb))); last first.
    by rewrite /Cs; ring.
  apply: lerD; last by apply: ler_wpM2l=> //; exact: ltW.
  by apply: ler_wpM2l; [rewrite invr_ge0 mulr_ge0 // ltW | rewrite lerDl].
have hk50 : 0 <= 1 + 2 / k5 by rewrite addr_ge0 // divr_ge0 // ltW.
have -> : ho_interior_core_constant delta Gamma * (a + bb) =
    Cs * (a + bb) * (1 + 2 / k5) + K * (a + bb).
  by rewrite /ho_interior_core_constant /= -/p -/k1 -/k2 -/k3 -/k4 -/k5 -/G0
    -/K -/Cs; ring.
rewrite (_ : s0 + (Qd * beta + s0 * (2 / k5)) =
  s0 * (1 + 2 / k5) + Qd * beta); last by ring.
by apply: lerD=> //; apply: ler_wpM2r.
Qed.
End HoInteriorEstimate.
