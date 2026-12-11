(** Federer (1969), 5.2.15, pp. 555–557: the case q = 2 near a point
    b of U. Choose c < c0 and M for A(b) as in [regularity_ellipticity_
    setup], then eps and Gamma by 5.2.14 for (c, M, delta), a convex
    ball W about psi(b) in V with alpha_p = ||D^p G(psi(b))|| + 1 as
    bounds of ||D^p G|| on W for p = 1, 2, 3, on which D^2 G stays
    within c0 - c of D^2 G(psi(b)), and rho <= 1/2 with U(b, rho) in U,
    psi(U(b, rho)) in W and rho^delta alpha_3 K <= min(c/2, eps), where
    K = 1 + Lip(f | U(b, rho)) + h_delta(Df) bounds the Hölder constant
    of psi. With r = rho/2, d = rho/6, R1 = rho - d, R0 = r + d and
    t_nu = d / (nu + 2), the difference quotients f_nu solve the
    systems of [regularity_q2_difference_quotient_equation] on U(b, R1)
    with data satisfying the hypotheses of
    [regularity_difference_quotient_limit] uniformly in nu, and they
    converge uniformly to D_i f on U(b, r). Hence D_i f is of class 1
    on U(b, r) with a Hölder condition for its differential; by
    [regularity_holder_jet_two_local] this is the local form of (7)
    for q = 2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  ProductInner InnerConvex GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  NormDifferentialUP NormClassOneUP NormRegularity
  NormBoundedLinearTopology ContinuousMultilinearUP
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential RealPower
  HolderConstant HolderConstantCalculus EllipticInwardBalls
  EllipticSystemForms FrozenSystemStatements EllipticDistributionLimitUP
  RegularityStatement
  DifferenceQuotientBasics RegularityEquationRestrict RegularityHolderStep
  DifferenceQuotientRegularity RegularityVectorWeakLimit RegularityQ2Data
  RegularityQ2Equation
  RegularityJetBounds RegularitySetup RegularityHolderTwoLocal
  RegularityQ2Bounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityQ2Local.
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
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation jet V G j := (@regularity_integrand_jet R m k V G j).
Local Notation second := (@regularity_second R m k).
Local Notation D := (@current_map_differential R m k).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).
Local Notation e := (@coordinate_basis R m).

(** Source for [regularity_closed_ball_norm]: the closed ball B(b, r)
    of Federer 2.8.1, p. 141, in norm form. *)
Lemma regularity_closed_ball_norm (b : T) (r : R) (x : X) :
  Bc b r x -> NX (x - b) <= r.
Proof.
by rewrite /metric_closed_ball /= inner_metric_distanceE -opprB inner_normN.
Qed.

(** Source for [regularity_small_radius]: for 0 < delta and 0 < a
    there is rho > 0 with rho^delta = a; used for the choice of rho
    in Federer 5.2.15, p. 555. *)
Lemma regularity_small_radius (delta a : R) :
  0 < delta -> 0 < a ->
  exists rho, 0 < rho /\ real_power rho delta = a.
Proof.
move=> hd ha; exists (real_power a delta^-1); split.
  exact: real_power_strictly_positive.
rewrite real_power_positive_iterate ?invr_gt0 ?(ltW ha) //.
by rewrite mulVf ?gt_eqF // real_power_one_exponent // ltW.
Qed.

(** Source for [regularity_power_le_one]: x^delta <= 1 for
    0 <= x <= 1 and delta > 0, Federer 2.4.12, p. 86. *)
Lemma regularity_power_le_one (x delta : R) :
  0 <= x -> x <= 1 -> 0 < delta -> real_power x delta <= 1.
Proof.
move=> hx hx1 hd; rewrite -(real_power_one_base delta).
exact: real_power_monotone.
Qed.

(** Source for [regularity_step_size]: the steps t_nu = d / (nu + 2)
    satisfy 0 < t_nu < d; they replace nu^-1, nu > 1/d, of Federer
    5.2.15, p. 556. *)
Lemma regularity_step_size (d : R) (n : nat) :
  0 < d -> 0 < d / (n%:R + 2) /\ d / (n%:R + 2) < d.
Proof.
move=> hd; have hn : (0 : R) <= n%:R := ler0n _ _.
have h2 : (1 : R) < n%:R + 2 by lra.
have h0 : (0 : R) < n%:R + 2 by lra.
split; first by rewrite divr_gt0.
by rewrite ltr_pdivrMr // ltr_pMr.
Qed.

(** Source for [regularity_sub_regroup]: the regrouping
    (a - b) - (c - d) = (a - c) - (b - d) for S_nu = P_nu - Q_nu in
    Federer 5.2.15, p. 556. *)
Lemma regularity_sub_regroup (Z : zmodType) (a b c d : Z) :
  (a - b) - (c - d) = (a - c) - (b - d).
Proof. by rewrite !opprB addrACA [RHS]addrACA [- c + _]addrC. Qed.

(** Source for [regularity_q2_local]: Federer 5.2.15, pp. 555–557,
    the case q = 2: near each point b of U the partial derivative
    D_i f is of class 1 on a ball U(b, r), and its differential
    satisfies a Hölder condition there. *)
Theorem regularity_q2_local (V : set P) (G : P -> R^o) (U : set X)
    (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) :
  federer_5_2_14_holds R m k -> federer_5_2_15_hypotheses 2 V G U f delta A ->
  forall (i : 'I_m) (b : T), U b -> exists r beta : R,
    0 < r /\ Bo b r `<=` U /\
    norm_class GX GY (Bo b r) (fun x => D U f x (e i)) 1%N /\
    is_holder_bound (Bo b r) (D (Bo b r) (fun x => D U f x (e i)) : T -> TH)
      delta beta.
Proof.
move=> h5214 [_ [hVo [hG [hUo [hf [hd0 [hd1 [hfin [hUV [h4 [h5 h6]]]]]]]]]]].
move=> i b hb.
have hG2 : norm_class GP GS V G 2 := norm_class_lower (isT : (2 <= 3)%N) hG.
have h12 : (0 : R) < 1 / 2 by lra.
have h121 : (1 / 2 : R) <= 1 by lra.
pose psi := regularity_lift U f.
pose z0 := psi b.
have hz0 : V z0 := hUV b hb.
(* the constants c, M and c0 for A(b) *)
pose M0 := ZNG 2%N (jet V G 2%N z0).
have hM00 : 0 <= M0 := regularity_jet_norm_nonnegative _.
have hA0 : (symmetric_operator_norm GH.1 NR (A b) <= M0%:E)%E.
  have hd := @regularity_form_distance R m k (A b) 0 M0 hM00.
  rewrite subr0 in hd; apply: hd=> s u.
  rewrite (_ : (0 : S_m H R^o 2) [tuple s; u] = 0) // sub0r normrN.
  rewrite h5 //; apply: le_trans (regularity_second_bound V G _ _ _) _.
  by rewrite !regularity_product_norm_hom.
have [c [M [c0 [hc [hcM [hcc0 [_ [_ hpert]]]]]]]] :=
  regularity_ellipticity_setup (h6 b hb) hA0.
have [eps [Gamma [heps h5214c]]] := h5214 c M delta hc hcM hd0 hd1.
(* the convex set W *)
have hc0c : 0 < c0 - c by rewrite subr_gt0.
have [r1 [hr1 [hV1 [_ hJ1]]]] := regularity_jet_local_bounds hG hz0 ltr01.
have [r2 [hr2 [_ hclose]]] :=
  regularity_second_local_close hG (isT : (2 <= 3)%N) hz0 hc0c.
pose rW := Num.min r1 r2.
have hrW : 0 < rW by rewrite lt_min hr1 hr2.
pose W := [set z : P | NP (z - z0) < rW].
have hW1 z : W z -> NP (z - z0) < r1.
  by move=> hz; apply: lt_le_trans hz _; rewrite ge_min lexx.
have hW2 z : W z -> NP (z - z0) < r2.
  by move=> hz; apply: lt_le_trans hz _; rewrite ge_min lexx orbT.
have hWV : W `<=` V by move=> z hz; exact: hV1 (hW1 z hz).
have hWc : is_inner_convex W.
  exact: (@regularity_norm_ball_convex R P NP GP z0 rW).
pose a1 := ZNG 1%N (jet V G 1%N z0) + 1.
pose a2 := ZNG 2%N (jet V G 2%N z0) + 1.
pose a3 := ZNG 3%N (jet V G 3%N z0) + 1.
have ha1 : 0 <= a1 by rewrite addr_ge0 ?regularity_jet_norm_nonnegative.
have ha2 : 0 <= a2 by rewrite addr_ge0 ?regularity_jet_norm_nonnegative.
have ha3 : 1 <= a3 by rewrite lerDr regularity_jet_norm_nonnegative.
have hb1 z : W z -> ZNG 1%N (jet V G 1%N z) <= a1.
  by move=> hz; exact: (hJ1 1%N isT z (hW1 z hz)).2.
have hb2 z : W z -> ZNG 2%N (jet V G 2%N z) <= a2.
  by move=> hz; exact: (hJ1 2%N isT z (hW1 z hz)).2.
have hb3 z : W z -> ZNG 3%N (jet V G 3%N z) <= a3.
  by move=> hz; exact: (hJ1 3%N isT z (hW1 z hz)).2.
have hclW z w1 w2 : W z ->
    `|second V G w1 w2 z - second V G w1 w2 z0| <= (c0 - c) * NP w1 * NP w2.
  by move=> hz; exact: hclose (hW2 z hz).
(* the Hölder constant of Df and the constants K, K1 *)
pose hF := fine (holder_constant [set x : T | U x] (D U f : T -> TH) delta).
have hHU : is_holder_bound [set x : T | U x] (D U f : T -> TH) delta hF.
  exact: (holder_constant_finite_value hfin).1.
have hF0 : 0 <= hF := hHU.1.
pose L := NH (D U f b) + hF.
have hL0 : 0 <= L by rewrite addr_ge0 ?inner_norm_nonnegative.
pose K := 1 + L + hF.
have hK : 0 < K by rewrite /K; clear -hL0 hF0; lra.
pose K1 := NH (D U f b) + hF + hF.
have hK10 : 0 <= K1.
  rewrite /K1; have hN := inner_norm_nonnegative hH (D U f b).
  by clear -hN hF0; lra.
(* the radius rho *)
have [rho0 [hrho0 hU0]] : norm_domain_interior NX U b.
  apply: (norm_domain_interior_neighbourhood GX U b).2.
  exact: open_nbhs_nbhs (conj hUo hb).
pose mc := Num.min (c / 2) eps.
have hmc : 0 < mc by rewrite lt_min heps andbT divr_gt0.
pose kap := Num.min (rW / K) (mc / (a3 * K)).
have ha3K : 0 < a3 * K by rewrite mulr_gt0 // (lt_le_trans ltr01 ha3).
have hkap : 0 < kap by rewrite lt_min !divr_gt0.
have [rho1 [hrho1 hrho1d]] := regularity_small_radius hd0 hkap.
pose rho := Num.min rho1 (Num.min rho0 (1 / 2)).
have hrho : 0 < rho by rewrite !lt_min hrho1 hrho0 h12.
have hrho_1 : rho <= rho1 by rewrite ge_min lexx.
have hrho_0 : rho <= rho0 by rewrite !ge_min lexx orbT.
have hrho_h : rho <= 1 / 2 by rewrite !ge_min lexx !orbT.
have hrhok : real_power rho delta <= kap.
  by rewrite -hrho1d; apply: real_power_monotone=> //; exact: ltW.
have hrho1p : real_power rho delta <= 1.
  exact: regularity_power_le_one (ltW hrho) (le_trans hrho_h h121) hd0.
have hball : Bo b rho `<=` U.
  move=> z; rewrite regularity_open_ball_norm /= => hz.
  have := hU0 (z - b) (lt_le_trans hz hrho_0).
  by rewrite addrC subrK.
have hInt (s : R) y : Bo b s y -> norm_domain_interior NX (Bo b s) y.
  exact: elliptic_euclidean_ball_interior.
have hfrho : norm_class GX GY (Bo b rho) f 1%N.
  exact: norm_class_one_open_subset hf hball (@hInt rho).
have hDagree y : Bo b rho y -> D (Bo b rho) f y = D U f y.
  by move=> hy; exact: current_map_differential_open_subset hf hball
    (hInt rho y hy).
have hHrho : is_holder_bound (Bo b rho) (D U f : T -> TH) delta hF.
  by split=> // x y hx hy; exact: hHU.2 x y (hball x hx) (hball y hy).
have hHrho' : is_holder_bound (Bo b rho) (D (Bo b rho) f : T -> TH) delta hF.
  split=> // x y hx hy; rewrite (hDagree x hx) (hDagree y hy).
  exact: hHrho.2.
have hLip x y : Bo b rho x -> Bo b rho y -> NY (f x - f y) <= L * NX (x - y).
  move=> hx hy.
  apply: le_trans (regularity_lipschitz_ball hf hball hd0 hHrho hx hy) _.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  rewrite lerD2l -[X in _ <= X]mulr1.
  exact: ler_pM hF0 (real_power_nonnegative _ _) (lexx _) hrho1p.
have hpsiH x y : Bo b rho x -> Bo b rho y ->
    NP (psi x - psi y) <= K * real_power (NX (x - y)) delta.
  move=> hx hy.
  have hl := regularity_lift_holder_ball hd0 (ltW hd1) hL0 hrho_h hHrho.
  exact: hl hLip x y hx hy.
have hpsiW y : Bo b rho y -> W (psi y).
  move=> hy; rewrite /W /=.
  have hb' : Bo b rho b by rewrite /metric_open_ball /= mdistxx.
  apply: le_lt_trans (hpsiH y b hy hb') _.
  have hyb : NX (y - b) < rho by move: hy; rewrite regularity_open_ball_norm.
  have hs := real_power_strict_monotone (inner_norm_nonnegative hX _) hyb hd0.
  have hs' : K * real_power (NX (y - b)) delta < K * real_power rho delta.
    by rewrite ltr_pM2l.
  apply: lt_le_trans hs' _.
  have hk1 : kap <= rW / K by rewrite ge_min lexx.
  apply: le_trans (ler_wpM2l (ltW hK) (le_trans hrhok hk1)) _.
  by rewrite mulrC divfK ?gt_eqF.
(* the radii r, d, R0, R1 *)
pose r := rho / 2.
pose d := rho / 6.
pose R1 := rho - d.
pose R0 := r + d.
have hr : 0 < r by rewrite divr_gt0.
have hd : 0 < d by rewrite divr_gt0.
have hrR0 : r < R0 by rewrite /R0 ltrDl.
have hR01 : R0 < R1 by rewrite /R0 /R1 /r /d; clear -hrho; lra.
have hd1' : d <= 1 by rewrite /d; clear -hrho hrho_h; lra.
pose E : set X := Bc b R1.
have hEb : E b.
  by rewrite /E /metric_closed_ball /= mdistxx /R1 /d; clear -hrho; lra.
have hBoE y : Bo b R1 y -> E y.
  by rewrite /E /metric_closed_ball /metric_open_ball /= => hy; exact: ltW.
(* the segments x + s e_i, 0 <= s <= t < d, from points of E *)
have hEpt t x s : t < d -> E x -> 0 <= s <= t -> Bo b rho (x + s *: e i).
  move=> htd hx /andP [hs0 hst].
  have hxb := regularity_closed_ball_norm hx.
  rewrite regularity_open_ball_norm /=.
  have -> : x + s *: e i - b = (x - b) + s *: e i by rewrite addrAC.
  apply: le_lt_trans (inner_norm_triangle hX _ _) _.
  rewrite inner_normZ regularity_coordinate_basis_norm mulr1 ger0_norm //.
  by rewrite /R1 in hxb; clear -hxb hst htd; lra.
have hEseg t x s : 0 < t -> t < d -> E x -> 0 <= s <= 1 ->
    Bo b rho (x + (s * t) *: e i).
  move=> ht htd hx /andP [hs0 hs1]; apply: hEpt htd hx _.
  apply/andP; split; first exact: mulr_ge0 hs0 (ltW ht).
  have h1 : 0 <= (1 - s) * t by rewrite mulr_ge0 ?subr_ge0 // ltW.
  by rewrite mulrBl mul1r subr_ge0 in h1.
have hEB t : 0 < t -> t < d -> forall x, E x -> forall s, 0 <= s <= 1 ->
    U (x + (s * t) *: e i) /\ W (psi (x + (s * t) *: e i)).
  move=> ht htd x hx s hs; have hy := hEseg t x s ht htd hx hs.
  by split; [exact: hball|exact: hpsiW].
have hEK t : 0 < t -> t < d -> forall x y, E x -> E y ->
    forall s, 0 <= s <= 1 ->
    NP (psi (x + (s * t) *: e i) - psi (y + (s * t) *: e i)) <=
      K * real_power (NX (x - y)) delta.
  move=> ht htd x y hx hy s hs.
  have -> : x - y = (x + (s * t) *: e i) - (y + (s * t) *: e i).
    by rewrite opprD addrACA subrr addr0.
  exact: hpsiH (hEseg t x s ht htd hx hs) (hEseg t y s ht htd hy hs).
have hEt t x : t < d -> E x -> Bo b (rho - t) x.
  move=> htd hx; rewrite regularity_open_ball_norm /=.
  have hxb := regularity_closed_ball_norm hx; rewrite /R1 in hxb.
  by clear -hxb htd; lra.
have hft t : 0 < t -> t < d -> forall x, E x ->
    NY (difference_quotient f i t x) <= K1.
  move=> ht htd x hx.
  have hxr := hEt t x htd hx.
  apply: le_trans (difference_quotient_sup_bound i ht (lexx t) hd0 hfrho
    hHrho' hxr) _.
  have hxr' : Bo b rho x.
    have := hEpt t x 0 htd hx; rewrite scale0r addr0; apply.
    by rewrite lexx ltW.
  apply: le_trans (lerD (current_differential_holder_sup hd0 hHrho' hxr')
    (lexx _)) _.
  have hb' : Bo b rho b by rewrite /metric_open_ball /= mdistxx.
  rewrite (hDagree b hb') /K1.
  have ht1 : real_power t delta <= 1.
    exact: regularity_power_le_one (ltW ht) (le_trans (ltW htd) hd1') hd0.
  have h1 := ler_wpM2l hF0 hrho1p; have h2 := ler_wpM2l hF0 ht1.
  rewrite mulr1 in h1 h2.
  exact: lerD (lerD (lexx _) h1) h2.
have hfth t : 0 < t -> t < d -> forall x y, E x -> E y ->
    NY (difference_quotient f i t x - difference_quotient f i t y) <=
      hF * real_power (NX (x - y)) delta.
  move=> ht htd x y hx hy.
  apply: regularity_difference_quotient_holder ht hfrho hHrho' _.
  by move=> s hs; split; exact: hEpt htd _ hs.
(* the data of the difference quotients *)
have ha3' : 0 <= a3 := le_trans ler01 ha3.
have hK1p : 0 <= 1 + K1 := addr_ge0 ler01 hK10.
pose sigma0 := a1 + a2 * (1 + K1).
pose sigma1 := a2 * K + (a3 * (1 + K1) * K + a2 * hF).
have hs00 : 0 <= sigma0 by rewrite addr_ge0 ?mulr_ge0.
have hs10 : 0 <= sigma1.
  exact: addr_ge0 (mulr_ge0 ha2 (ltW hK))
    (addr_ge0 (mulr_ge0 (mulr_ge0 ha3' hK1p) (ltW hK)) (mulr_ge0 ha2 hF0)).
pose Sd t x := regularity_q2_P V G U f i t x - regularity_q2_Q V G U f i t x.
have hSholder t : 0 < t -> t < d ->
    is_holder_bound (E : set T) (Sd t : T -> TH) delta sigma1.
  move=> ht htd; split=> // x y hx hy; rewrite !inner_metric_distanceE.
  rewrite /Sd regularity_sub_regroup.
  apply: le_trans (inner_norm_triangle hH _ _) _; rewrite inner_normN.
  apply: le_trans (lerD (regularity_q2_P_holder hG hWV hWc ha2 (ltW hK) hb2
    hf hUV (hEB t ht htd) (hEK t ht htd) hx hy)
    (regularity_q2_Q_holder hG hWV hWc ha2 ha3' (ltW hK) hK10 hF0 hb2 hb3
    (hEB t ht htd) (hEK t ht htd) (hft t ht htd) (hfth t ht htd) hx hy)) _.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /sigma1; ring.
have hEclose t : 0 < t -> t < d -> (symmetric_operator_norm GH.1 NR
    (A b - regularity_q2_coefficient V G U f i t b)%R <= (c0 - c)%:E)%E.
  move=> ht htd.
  have hcl := regularity_q2_coefficient_close hG hWV hWc (hEB t ht htd) hEb.
  have hcl2 := hcl _ _ (ltW hc0c) (h5 b hb).
  exact: hcl2 hclW.
have hR1rho : real_power R1 delta <= real_power rho delta.
  apply: real_power_monotone hd0; last by rewrite /R1 gerBl ltW.
  by rewrite /R1 /d; clear -hrho; lra.
have hsmall : real_power R1 delta * (a3 * K) <= mc.
  have hk2 : kap <= mc / (a3 * K) by rewrite ge_min lexx orbT.
  apply: le_trans (ler_wpM2r (ltW ha3K)
    (le_trans hR1rho (le_trans hrhok hk2))) _.
  by rewrite divfK ?gt_eqF.
pose tn n := d / (n%:R + 2).
have hstep n : 0 < tn n /\ tn n < d := regularity_step_size n hd.
have hfinrho : (holder_constant (Bo b rho) (D (Bo b rho) f : T -> TH) delta
    < +oo)%E.
  exact: le_lt_trans (holder_constant_least_finite hHrho') (ltry _).
have hBrE (s : R) x : s <= R1 -> Bc b s x -> E x.
  by rewrite /E /metric_closed_ball /= => hs hx; exact: le_trans hx hs.
have hrrho : r < rho by rewrite /r; clear -hrho; lra.
have hBorE x : Bo b r x -> E x.
  move=> hx; apply: hBoE; rewrite /metric_open_ball /=.
  by apply: lt_trans hx _; exact: lt_trans hrR0 hR01.
have [hw1 [hwH _]] : norm_class GX GY (Bo b r) (fun x => D U f x (e i)) 1%N
    /\ is_holder_bound (Bo b r)
      (D (Bo b r) (fun x => D U f x (e i)) : T -> TH) delta
      (@regularity_step_bound R m c M Gamma delta r R0 R1 K1 sigma0 sigma1)
    /\ elliptic_compact_uniform_limit_on (Bo b r)
      (fun n => (D (Bo b r) (difference_quotient f i (tn n)) : T -> TH))
      (D (Bo b r) (fun x => D U f x (e i)) : T -> TH).
  apply: (@regularity_difference_quotient_limit R m k c M delta eps Gamma
    (fun n => regularity_q2_coefficient V G U f i (tn n))
    (fun n => Sd (tn n)) (fun n => difference_quotient f i (tn n))
    (fun x => D U f x (e i)) b r R0 R1 (a3 * K) K1 sigma0 sigma1)
    => //.
  - exact: ltW.
  - move=> n; have [ht htd] := hstep n.
    exact (difference_quotient_class_one i ht (ltW htd) hfrho).
  - move=> n; have [ht htd] := hstep n.
    have hle := difference_quotient_holder_constant i ht (ltW htd) hfrho
      hfinrho (fun x (hx : Bo b R1 x) => hx).
    apply: le_lt_trans hle _.
    have h2t : (0 <= (2 / tn n)%:E)%E.
      by rewrite lee_fin divr_ge0 // ltW.
    apply: le_lt_trans (lee_pmul h2t (holder_constant_nonnegative _ _ _)
      (lexx _) (holder_constant_least_finite hHrho')) _.
    by rewrite -EFinM ltry.
  - move=> n x hx; have [ht htd] := hstep n.
    exact: hft _ ht htd x (hBoE x hx).
  - move=> n; have [ht htd] := hstep n.
    apply: holder_constant_class_zero (@hInt R1) hd0 _.
    apply: le_lt_trans (holder_constant_least_finite (c := sigma1) _) (ltry _).
    split=> // x y hx hy.
    exact: (hSholder _ ht htd).2 x y (hBoE x hx) (hBoE y hy).
  - move=> n x hx; have [ht htd] := hstep n; have hxE := hBoE x hx.
    rewrite /Sd; apply: le_trans (inner_norm_triangle hH _ _) _.
    rewrite inner_normN.
    exact: lerD (regularity_q2_P_bound hG ha1 hb1 hf hUV (hEB _ ht htd) hxE)
      (regularity_q2_Q_bound hG hWV hWc ha2 hK10 hb2 (hEB _ ht htd)
      (hft _ ht htd) hxE).
  - move=> n; have [ht htd] := hstep n.
    apply: holder_constant_least_finite; split=> // x y hx hy.
    have hR0 : R0 <= R1 := ltW hR01.
    exact: (hSholder _ ht htd).2 x y (hBrE R0 x hR0 hx) (hBrE R0 y hR0 hy).
  - move=> n; have [ht htd] := hstep n.
    exact: (hpert _ (hEclose _ ht htd)).1.
  - move=> n; have [ht htd] := hstep n.
    exact: (hpert _ (hEclose _ ht htd)).2.
  - move=> n; have [ht htd] := hstep n.
    split; first by rewrite mulr_ge0 // ltW.
    move=> x y hx hy; rewrite inner_metric_distanceE.
    exact (regularity_q2_coefficient_holder hG hWV hWc ha3' (ltW hK) hb3
      (hEB _ ht htd) (hEK _ ht htd) hx hy).
  - by apply: le_trans hsmall _; rewrite ge_min lexx.
  - by apply: le_trans hsmall _; rewrite ge_min lexx orbT.
  - move=> n; have [ht htd] := hstep n.
    have hdrho : d < rho by rewrite /d; clear -hrho; lra.
    have hseg x : Bo b (rho - d) x -> forall s, 0 <= s <= 1 ->
        V (regularity_segment U f i (tn n) x s).
      move=> hx s hs; apply: hWV.
      exact (regularity_segment_convex hWc (hEB _ ht htd) (hBoE x hx) hs).
    exact: regularity_q2_difference_quotient_equation hG2 hUo hf h4 hUV ht htd
      hdrho hball hseg.
  - apply: holder_constant_class_zero (@hInt r) hd0 _.
    apply: le_lt_trans (holder_constant_least_finite (c := hF) _) (ltry _).
    split=> // x y hx hy; rewrite !inner_metric_distanceE.
    rewrite -regularity_hom_subE.
    apply: le_trans (hilbert_hom_apply_bound _ _) _.
    rewrite regularity_coordinate_basis_norm mulr1.
    have hxU : U x by apply: hball; exact: lt_trans hx hrrho.
    have hyU : U y by apply: hball; exact: lt_trans hy hrrho.
    by have := hHU.2 x y hxU hyU; rewrite !inner_metric_distanceE.
  - move=> e0 he0.
    have hF1 : 0 < hF + 1 by rewrite ltr_wpDl.
    have [tau [htau htaud]] := regularity_small_radius hd0 (divr_gt0 he0 hF1).
    have [N hN] : exists N : nat, d / tau < N%:R.
      by exists (Num.Def.archi_bound (d / tau)); exact: archi_boundP
        (ltW (divr_gt0 hd htau)).
    exists N=> n hn x hx; have [ht htd] := hstep n.
    have hxE := hBorE x hx.
    have hu := difference_quotient_uniform i ht (lexx _) hd0 hfrho hHrho'
      (hEt _ x htd hxE).
    have hxrho : Bo b rho x by apply: lt_trans hx hrrho.
    rewrite (hDagree x hxrho) in hu.
    apply: le_lt_trans hu _.
    have htt : tn n < tau.
      have hn2 : (0 : R) < n%:R + 2 by have := ler0n R n; clear; lra.
      rewrite /tn ltr_pdivrMr //.
      rewrite ltr_pdivrMr // in hN.
      have hNn : (N%:R : R) <= n%:R by rewrite ler_nat.
      have hNt := ler_wpM2r (ltW htau) hNn.
      rewrite mulrDr; clear -hN htau hNt; lra.
    have hp := real_power_strict_monotone (ltW ht) htt hd0.
    rewrite htaud in hp.
    apply: le_lt_trans (ler_wpM2l hF0 (ltW hp)) _.
    rewrite mulrA ltr_pdivrMr //.
    by rewrite mulrDr mulr1 [hF * e0]mulrC ltrDl.
exists r, (@regularity_step_bound R m c M Gamma delta r R0 R1 K1 sigma0
  sigma1); split=> //; split=> //.
by move=> x hx; apply: hball; exact: lt_trans hx hrrho.
Qed.

(** Source for [regularity_q2_holder_jet]: Federer 5.2.15, p. 554,
    conclusion (7) for q = 2: f is of class 2 on U and D^2 f satisfies
    Hölder conditions with exponent delta on the compact subsets of
    U, from [regularity_q2_local] and [regularity_holder_jet_two_local]. *)
Corollary regularity_q2_holder_jet (V : set P) (G : P -> R^o) (U : set X)
    (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) :
  federer_5_2_14_holds R m k -> federer_5_2_15_hypotheses 2 V G U f delta A ->
  is_holder_jet_class hY U f 2 delta.
Proof.
move=> h5214 hyp; have [_ [_ [_ [hUo [hf [hd0 _]]]]]] := hyp.
exact: regularity_holder_jet_two_local hd0 hUo hf
  (regularity_q2_local h5214 hyp).
Qed.
End RegularityQ2Local.
