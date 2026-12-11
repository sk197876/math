(** MK2.tex, thm:ho, proof of the case q = 2, ll. 2853–2960
    (eq:ho:H-vs-E, eq:ho:base-nu, eq:ho:PQ, eq:ho:base-est,
    eq:ho:F2), with Federer (1969), 5.2.15, pp. 555–557: the estimate
    of the second derivatives.

    Under hypotheses (i)–(vii) of thm:ho (any q >= 2) and the smallness
    condition (viii) with eps = min(eps_0, c/4), where eps_0 is the
    number of 5.2.14 for (c, M, delta), the partial derivative D_i f
    is of class 1 on U(b, 13 rho / 16) and

      |D D_i f|_(oo,B(b,rho_2)) + rho^delta h_delta(D D_i f|B(b,rho_2))
        <= Delta_2 (Lambda (1 + E))^3 / rho,

    rho_2 = 3 rho / 4, where Delta_2 depends only on m, n, delta, c, M
    and the constant of 5.2.14. MK2 obtains (Lambda (1 + E))^3 in
    (eq:ho:F2) after multiplication by rho.

    Proof (MK2 ll. 2878–2945). The difference quotients
    f_t = t^-1 (f(. + t e_i) - f), 0 < t < rho / 8, solve on U(b, R),
    R = 7 rho / 8, the systems of [regularity_q2_difference_quotient_
    equation] with coefficients A_t in W(c, M) ([ho_q2_coefficient_
    bound]), Hölder constant alpha_3 h_delta(psi), and data P_t - Q_t
    bounded by the bounds of RegularityQ2Bounds.v. The interior
    estimate [ho_interior_estimate] (MK2 lem:H, eq:H:concl) with inner
    radius rho_2 bounds the scaled norms of D f_t uniformly; the limit
    t -> 0 ([regularity_difference_quotient_limit], with 5.2.2) and
    [ho_scaled_norm_pointwise_limit] transfer the bound to D D_i f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  ProductInner InnerConvex GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  NormDifferentialUP NormClassOneUP NormRegularity
  NormBoundedLinearTopology ContinuousMultilinearUP
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential RealPower
  RealPowerExponentOrder HolderConstant HolderConstantCalculus
  EllipticInwardBalls EllipticSystemForms FrozenSystemStatements
  EllipticDistributionLimitUP RegularityStatement DifferenceQuotientBasics
  RegularityEquationRestrict RegularityHolderStep
  DifferenceQuotientRegularity RegularityVectorWeakLimit RegularityQ2Data
  RegularityQ2Equation RegularityJetBounds RegularitySetup
  RegularityHolderTwoLocal RegularityQ2Bounds RegularityQ2Local
  RegularityLinearBounds HoStatement HoLegendre HoScaledNormLaws
  HoInteriorBounds HoLimitClosure HoQ2Setup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoQ2Estimate.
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
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation TP := (real_norm_metric_space GP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NR GP GS).
Local Notation D := (@current_map_differential R m k).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).
Local Notation e := (@coordinate_basis R m).

(** Source for [ho_q2_arithmetic]: the final count of MK2 thm:ho,
    (eq:ho:F2), ll. 2940–2945: with 1 <= L, rho <= L, S <= L,
    sigma_0 <= 2 L and tau^delta sigma_1 <= 7 L^2, one has
    8 Gamma (8 S / rho + sigma_0 + tau^delta sigma_1)
      <= 136 Gamma L^3 / rho. *)
Lemma ho_q2_arithmetic (Gam rho L S s0 x : R) :
  0 <= Gam -> 0 < rho -> 1 <= L -> rho <= L -> 0 <= S -> S <= L ->
  0 <= s0 -> s0 <= 2 * L -> 0 <= x -> x <= 7 * L ^+ 2 ->
  8 * (Gam * (8 / rho * S + (s0 + x))) <= 136 * Gam * L ^+ 3 / rho.
Proof.
move=> hG hr hL1 hrL hS hSL hs0 hs0L hx hxL.
rewrite ler_pdivlMr // !exprS expr0 !mulr1 in hxL *.
have hi : rho * rho^-1 = 1 by rewrite divff // gt_eqF.
have -> : 8 * (Gam * (8 / rho * S + (s0 + x))) * rho =
    8 * Gam * (8 * S * (rho * rho^-1) + rho * (s0 + x)) by ring.
rewrite hi mulr1.
have h0 : 0 <= s0 + x by rewrite addr_ge0.
have u1 : rho * (s0 + x) <= L * (2 * L + 7 * (L * L)).
  by apply: ler_pM; [exact: ltW|exact: h0|exact: hrL|exact: lerD].
have hLL : L <= L * L by nra.
have hLLL : L * L <= L * (L * L) by nra.
have h1 : 8 * S + rho * (s0 + x) <= 17 * (L * (L * L)) by nra.
nra.
Qed.

(** Source for [ho_q2_estimate]: MK2 thm:ho, proof for q = 2,
    ll. 2853–2945, (eq:ho:base-est) and (eq:ho:F2), with lem:H and
    Federer 5.2.15, pp. 555–557. *)
Theorem ho_q2_estimate (c M delta eps0 Gamma0 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists Delta2 : R, 0 < Delta2 /\
  forall (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (i : 'I_m) (E : R),
    ho_hypotheses c M q V G U f delta A b rho Z alpha ->
    ho_smallness (Num.min eps0 (c / 4)) V U f delta b rho alpha ->
    ho_E U f b rho delta = E%:E ->
    norm_class GX GY (Bo b (13 / 16 * rho)) (fun x => D U f x (e i)) 1%N /\
    (@ho_scaled_norm R T TH NH
      (D (Bo b (13 / 16 * rho)) (fun x => D U f x (e i)) : T -> TH)
      (Bc b (ho_radius rho 2)) rho delta <=
      (Delta2 * (ho_lambda rho alpha q * (1 + E)) ^+ 3 / rho)%:E)%E.
Proof.
move=> h5214 hc hcM hd0 hd1.
have hcM' : c <= M := ltW hcM.
have hM0 : 0 <= M := ltW (lt_trans hc hcM).
have [Gam [hGam hEst]] := ho_interior_estimate h5214 hc hcM' hd0.
exists (136 * Gam); split; first by rewrite mulr_gt0.
move=> q V G U f A b rho Z alpha i E hyp hsmall hE.
have [hq [hVo [hG [hUo [hf [hfin [hUV [h4 [h5 [hrho [hBU [hZV [hZc
  [hpsiZ [hal hUps]]]]]]]]]]]]]]] := hyp.
have hq3 : (3 <= q.+1)%N by [].
have hG3 : norm_class GP GS V G 3 := norm_class_lower hq3 hG.
have hG2 : norm_class GP GS V G 2 := norm_class_lower (isT : (2 <= 3)%N) hG3.
have hZc' : is_inner_convex Z.
  by move=> z w hz hw s hs0 hs1; apply: hZc=> //; rewrite hs0 hs1.
set Lam := ho_lambda rho alpha q.
have hLam1 : 1 <= Lam := ho_lambda_ge1 rho alpha q.
have hLrho : rho <= Lam := ho_lambda_radius rho alpha q.
have hLa p : (p <= 3)%N -> alpha p <= Lam.
  by move=> hp; apply: ho_lambda_alpha; exact: leq_trans hp hq3.
have hb : Bc b rho b by rewrite /metric_closed_ball /= mdistxx ltW.
have ha0 p : (p <= 3)%N -> 0 <= alpha p.
  move=> hp; apply: le_trans (hal p _ _ (hpsiZ b hb)); last first.
    exact: leq_trans hp hq3.
  exact: regularity_jet_norm_nonnegative.
have ha1 := ha0 1%N isT; have ha2 := ha0 2%N isT; have ha3 := ha0 3%N isT.
have hb1 z : Z z -> ZNG 1%N (regularity_integrand_jet V G 1%N z) <= alpha 1%N.
  by move=> hz; exact: hal 1%N z isT hz.
have hb2 z : Z z -> ZNG 2%N (regularity_integrand_jet V G 2%N z) <= alpha 2%N.
  by move=> hz; exact: hal 2%N z (leq_trans (isT : (2 <= 3)%N) hq3) hz.
have hb3 z : Z z -> ZNG 3%N (regularity_integrand_jet V G 3%N z) <= alpha 3%N.
  by move=> hz; exact: hal 3%N z (leq_trans (isT : (3 <= 3)%N) hq3) hz.
(* E, S and hB *)
have [S [hB [hS0 [hB0 [hSb [hHB hEe]]]]]] :=
  ho_E_split (ltW hrho) hd0 hBU hfin.
have hEv : E = S + real_power rho delta * hB.
  by apply/eqP; rewrite -eqe -hE hEe.
have hPr0 : 0 <= real_power rho delta := real_power_nonnegative _ _.
have hSE : S <= E by rewrite hEv lerDl mulr_ge0.
have hBE : real_power rho delta * hB <= E by rewrite hEv lerDr.
(* the Hölder constant of psi *)
set Kpsi := (1 + S) * (2 * rho / real_power (2 * rho) delta) + hB.
have hpsiH := ho_lift_holder_closed hf hBU hrho hd0 (ltW hd1) hS0 hSb hHB.
have hKs : real_power rho delta * Kpsi <= 2 * rho * (1 + S) +
    real_power rho delta * hB := ho_lift_holder_scale hB hrho hd0 hS0.
have [Kp [hKpE hKp0]] : exists Kp : R,
    holder_constant (Bc b rho) (regularity_lift U f : T -> TP) delta =
      Kp%:E /\ 0 <= Kp.
  have h1 := holder_constant_least_finite hpsiH.
  have h0 := holder_constant_nonnegative (Bc b rho)
    (regularity_lift U f : T -> TP) delta.
  move: h0 h1; case: (holder_constant _ _ _)=> [Kp| |] //.
  by rewrite !lee_fin=> h0 _; exists Kp.
have hKpK : Kp <= Kpsi.
  by rewrite -lee_fin -hKpE; exact: holder_constant_least_finite hpsiH.
have hKpH : is_holder_bound (Bc b rho) (regularity_lift U f : T -> TP)
    delta Kp by apply: holder_constant_finite_bound; rewrite hKpE.
have hsmall' : real_power rho delta * alpha 3%N * Kp <=
    Num.min eps0 (c / 4).
  by move: hsmall; rewrite /ho_smallness hKpE -EFinM lee_fin.
(* radii *)
pose R1 := 7 / 8 * rho.
pose r2 := 13 / 16 * rho.
pose R0 := 27 / 32 * rho.
pose rr := ho_radius rho 2.
pose d := rho / 8.
pose tau := R1 - rr.
have hrr : rr = 3 / 4 * rho.
  rewrite /rr /ho_radius expr2.
  have -> : (2 : R)^-1 + (2 * 2)^-1 = 3 / 4.
    by field.
  by rewrite mulrC.
have htau : tau = rho / 8 by rewrite /tau hrr /R1; field.
have hR1d : rho - d = R1 by rewrite /R1 /d; field.
have hd : 0 < d by rewrite divr_gt0.
have hrr0 : 0 < rr by rewrite hrr mulr_gt0.
have hr20 : 0 < r2 by rewrite mulr_gt0.
have hrrr2 : rr < r2 by rewrite hrr /r2; lra.
have hr2R0 : r2 < R0 by rewrite /r2 /R0; lra.
have hR0R1 : R0 < R1 by rewrite /R0 /R1; lra.
have hR1rho : R1 < rho by rewrite /R1; lra.
have hrrR1 : rr < R1 by rewrite hrr /R1; lra.
have htau0 : 0 < tau by rewrite htau divr_gt0.
have hInt (s : R) y : Bo b s y -> norm_domain_interior NX (Bo b s) y.
  exact: elliptic_euclidean_ball_interior.
have hBoBc (s : R) x : Bo b s x -> Bc b s x.
  by rewrite /metric_closed_ball /metric_open_ball /=; exact: ltW.
have hBcBc (s s' : R) x : s <= s' -> Bc b s x -> Bc b s' x.
  by rewrite /metric_closed_ball /= => hs hx; exact: le_trans hx hs.
have hball : Bo b rho `<=` U by move=> x hx; exact: hBU (hBoBc _ _ hx).
(* the segments from points of B(b, R1) *)
have hshift t x s : 0 < t -> t < d -> Bc b R1 x -> 0 <= s <= 1 ->
    Bo b rho (x + (s * t) *: e i).
  move=> ht htd hx /andP [hs0 hs1].
  apply: (metric_open_ball_coordinate_shift (d := t)).
  - exact: mulr_ge0 hs0 (ltW ht).
  - by rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r=> //; exact: ltW.
  - change (is_true (mdist b x < rho - t)).
    apply: le_lt_trans hx _; rewrite -hR1d; lra.
have hEB t : 0 < t -> t < d -> forall x, Bc b R1 x -> forall s, 0 <= s <= 1 ->
    U (x + (s * t) *: e i) /\ Z (regularity_lift U f (x + (s * t) *: e i)).
  move=> ht htd x hx s hs; have hy := hshift t x s ht htd hx hs.
  by split; [exact: hball|apply: hpsiZ; exact: hBoBc].
have hEK t : 0 < t -> t < d -> forall x y, Bc b R1 x -> Bc b R1 y ->
    forall s, 0 <= s <= 1 ->
    NP (regularity_lift U f (x + (s * t) *: e i) -
      regularity_lift U f (y + (s * t) *: e i)) <=
      Kp * real_power (NX (x - y)) delta.
  move=> ht htd x y hx hy s hs.
  have hx' := hBoBc _ _ (hshift t x s ht htd hx hs).
  have hy' := hBoBc _ _ (hshift t y s ht htd hy hs).
  have := hKpH.2 _ _ hx' hy'.
  rewrite real_norm_metric_distanceE inner_metric_distanceE.
  by rewrite opprD addrACA subrr addr0.
(* f on U(b, rho) *)
have hfrho : norm_class GX GY (Bo b rho) f 1%N.
  exact: norm_class_one_open_subset hf hball (@hInt rho).
have hDagree y : Bo b rho y -> D (Bo b rho) f y = D U f y.
  by move=> hy; exact: current_map_differential_open_subset hf hball
    (hInt rho y hy).
have hHrho : is_holder_bound (Bo b rho) (D (Bo b rho) f : T -> TH) delta hB.
  split=> // x y hx hy; rewrite (hDagree x hx) (hDagree y hy).
  exact: hHB.2 x y (hBoBc _ _ hx) (hBoBc _ _ hy).
have hF := current_map_differential_class_one_field hf.
(* the difference quotients *)
have hft t : 0 < t -> t < d -> forall x, Bc b R1 x ->
    NY (difference_quotient f i t x) <= S.
  move=> ht htd x hx.
  have hseg s : 0 <= s <= 1 ->
      has_norm_differential NX NY U f (x + s *: (t *: e i))
        (D U f (x + s *: (t *: e i))) /\
      NY (D U f (x + s *: (t *: e i)) (t *: e i)) <= S * t.
    move=> hs; have hy := hshift t x s ht htd hx hs.
    rewrite scalerA; split.
      exact: norm_class_one_differential hF _ (hball _ hy).
    apply: le_trans (hilbert_hom_apply_bound _ _) _.
    rewrite inner_normZ regularity_coordinate_basis_norm mulr1.
    rewrite ger0_norm; last exact: ltW.
    have hn := hSb _ (hBoBc _ _ hy); have h0 := ltW ht; nra.
  have hmv := @regularity_linear_segment_bound R X Y NX NY GX GY U f (D U f)
    x (t *: e i) (S * t) (mulr_ge0 hS0 (ltW ht)) hseg.
  rewrite /difference_quotient inner_normZ ger0_norm; last first.
    by rewrite invr_ge0 ltW.
  by rewrite ler_pdivrMl // mulrC.
have hfth t : 0 < t -> t < d -> forall x y, Bc b R1 x -> Bc b R1 y ->
    NY (difference_quotient f i t x - difference_quotient f i t y) <=
      hB * real_power (NX (x - y)) delta.
  move=> ht htd x y hx hy.
  apply: (regularity_difference_quotient_holder ht hfrho hHrho).
  move=> s /andP [hs0 hst].
  have hs : 0 <= s / t <= 1.
    apply/andP; split; first exact: divr_ge0 hs0 (ltW ht).
    by rewrite ler_pdivrMr // mul1r.
  have e1 : s = s / t * t by rewrite divfK ?gt_eqF.
  by rewrite e1; split; exact: hshift.
(* the data P_t - Q_t *)
pose sigma0 := alpha 1%N + alpha 2%N * (1 + S).
pose sigma1 := alpha 2%N * Kp + (alpha 3%N * (1 + S) * Kp + alpha 2%N * hB).
have hS1p : 0 <= 1 + S by rewrite addr_ge0.
have hs00 : 0 <= sigma0 by rewrite addr_ge0 ?mulr_ge0.
have hs10 : 0 <= sigma1 by rewrite !addr_ge0 ?mulr_ge0.
pose Sd t x := regularity_q2_P V G U f i t x - regularity_q2_Q V G U f i t x.
have hSholder t : 0 < t -> t < d ->
    is_holder_bound (Bc b R1 : set T) (Sd t : T -> TH) delta sigma1.
  move=> ht htd; split=> // x y hx hy; rewrite !inner_metric_distanceE.
  rewrite /Sd regularity_sub_regroup.
  apply: le_trans (inner_norm_triangle hH _ _) _; rewrite inner_normN.
  apply: le_trans (lerD (regularity_q2_P_holder hG3 hZV hZc' ha2 hKp0 hb2
    hf hUV (hEB t ht htd) (hEK t ht htd) hx hy)
    (regularity_q2_Q_holder hG3 hZV hZc' ha2 ha3 hKp0 hS0 hB0 hb2 hb3
    (hEB t ht htd) (hEK t ht htd) (hft t ht htd) (hfth t ht htd) hx hy)) _.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /sigma1; ring.
have hSbound t : 0 < t -> t < d -> forall x, Bc b R1 x ->
    NH (Sd t x) <= sigma0.
  move=> ht htd x hx.
  rewrite /Sd; apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normN.
  exact: lerD (regularity_q2_P_bound hG3 ha1 hb1 hf hUV (hEB _ ht htd) hx)
    (regularity_q2_Q_bound hG3 hZV hZc' ha2 hS0 hb2 (hEB _ ht htd)
    (hft _ ht htd) hx).
(* the coefficients A_t *)
have hAt t : 0 < t -> t < d -> forall x, Bc b R1 x ->
    is_strong_ellipticity_bound (regularity_q2_coefficient V G U f i t x) c
    /\ (symmetric_operator_norm GH.1 NR
      (regularity_q2_coefficient V G U f i t x) <= M%:E)%E.
  move=> ht htd x hx.
  apply: ho_q2_coefficient_bound hG2 hZV hc hM0 _ hUps.
  by move=> s hs; exact (regularity_segment_convex hZc' (hEB t ht htd) hx hs).
have hAh t : 0 < t -> t < d ->
    elliptic_coefficient_holder_bound (Bc b R1)
      (regularity_q2_coefficient V G U f i t) delta (alpha 3%N * Kp).
  move=> ht htd; split; first by rewrite mulr_ge0.
  move=> x y hx hy; rewrite inner_metric_distanceE.
  exact (regularity_q2_coefficient_holder hG3 hZV hZc' ha3 hKp0 hb3
    (hEB _ ht htd) (hEK _ ht htd) hx hy).
have hR1p : real_power R1 delta <= real_power rho delta.
  by apply: real_power_monotone hd0; [rewrite /R1 mulr_ge0 // ltW|exact: ltW].
have hsmallR : real_power R1 delta * (alpha 3%N * Kp) <= Num.min eps0 (c / 4).
  apply: le_trans hsmall'; rewrite mulrA.
  by apply: ler_wpM2r=> //; apply: ler_wpM2r.
have hc4 : c / 4 <= c / 2 by rewrite ler_pM2l // lef_pV2 ?posrE //; lra.
have hsc : real_power R1 delta * (alpha 3%N * Kp) <= c / 2.
  by apply: le_trans hsmallR _; rewrite ge_min hc4 orbT.
have heps : real_power R1 delta * (alpha 3%N * Kp) <= eps0.
  by apply: le_trans hsmallR _; rewrite ge_min lexx.
(* the equations *)
have hEq t : 0 < t -> t < d ->
    regularity_weak_equation (Bo b R1) (regularity_q2_coefficient V G U f i t)
      (Sd t) (difference_quotient f i t).
  move=> ht htd.
  have hdrho : d < rho by rewrite /d; lra.
  have hseg x : Bo b (rho - d) x -> forall s, 0 <= s <= 1 ->
      V (regularity_segment U f i t x s).
    move=> hx s hs; apply: hZV.
    apply: (regularity_segment_convex hZc' (hEB _ ht htd)) => //.
    by rewrite -hR1d; exact: hBoBc.
  have := regularity_q2_difference_quotient_equation hG2 hUo hf h4 hUV ht htd
    hdrho hball hseg.
  by rewrite hR1d.
(* the steps t_n *)
pose tn n := d / (n%:R + 2).
have hstep n : 0 < tn n /\ tn n < d := regularity_step_size n hd.
have hgc n : norm_class GX GY (Bo b R1) (difference_quotient f i (tn n)) 1%N.
  have [ht htd] := hstep n.
  by have := difference_quotient_class_one i ht (ltW htd) hfrho; rewrite hR1d.
have hfinrho : (holder_constant (Bo b rho) (D (Bo b rho) f : T -> TH) delta
    < +oo)%E.
  exact: le_lt_trans (holder_constant_least_finite hHrho) (ltry _).
have hgh n : (holder_constant (Bo b R1)
    (D (Bo b R1) (difference_quotient f i (tn n)) : T -> TH) delta
    < +oo)%E.
  have [ht htd] := hstep n.
  have hle := difference_quotient_holder_constant i ht (ltW htd) hfrho
    hfinrho (fun x (hx : Bo b (rho - d) x) => hx).
  rewrite hR1d in hle; apply: le_lt_trans hle _.
  have h2t : (0 <= (2 / tn n)%:E)%E by rewrite lee_fin divr_ge0 // ltW.
  apply: le_lt_trans (lee_pmul h2t (holder_constant_nonnegative _ _ _)
    (lexx _) (holder_constant_least_finite hHrho)) _.
  by rewrite -EFinM ltry.
have hSc n : norm_class_zero NX NH (Bo b R1) (Sd (tn n)).
  have [ht htd] := hstep n.
  apply: holder_constant_class_zero (@hInt R1) hd0 _.
  apply: le_lt_trans (holder_constant_least_finite (c := sigma1) _) (ltry _).
  split=> // x y hx hy.
  exact: (hSholder _ ht htd).2 x y (hBoBc _ _ hx) (hBoBc _ _ hy).
(* the interior estimate for every n (MK2 eq:ho:base-est) *)
pose C := Gam * (tau^-1 * S + (sigma0 + real_power tau delta * sigma1)).
have hbound n : (@ho_scaled_norm R T TH NH
    (D (Bo b R1) (difference_quotient f i (tn n)) : T -> TH)
    (Bc b rr) tau delta <= C%:E)%E.
  have [ht htd] := hstep n.
  have [_ hE2] := hEst (regularity_q2_coefficient V G U f i (tn n))
    (Sd (tn n)) (difference_quotient f i (tn n)) b rr R1 (alpha 3%N * Kp)
    hrr0 hrrR1 (hAt _ ht htd) (hAh _ ht htd) hsmallR (hgc n) (hgh n)
    (hSc n) (hEq _ ht htd).
  rewrite -/tau in hE2; apply: le_trans hE2 _.
  have hsup : (ereal_sup [set (NY (difference_quotient f i (tn n) x))%:E |
      x in Bo b R1] <= S%:E)%E.
    apply: ge_ereal_sup=> _ [x hx <-]; rewrite lee_fin.
    exact: hft _ ht htd x (hBoBc _ _ hx).
  have hSS : (@ho_scaled_norm R T TH NH (Sd (tn n) : T -> TH) (Bc b R1)
      tau delta <= (sigma0 + real_power tau delta * sigma1)%:E)%E.
    apply: ho_scaled_norm_bound; first exact: hSbound _ ht htd.
    exact: holder_constant_least_finite (hSholder _ ht htd).
  rewrite /C EFinM EFinD EFinM; apply: lee_wpmul2l.
    by rewrite lee_fin ltW.
  apply: leeD=> //; apply: lee_wpmul2l=> //.
  by rewrite lee_fin invr_ge0 ltW.
(* the limit (MK2 l. 2938) *)
have hBor2 x : Bo b r2 x -> Bc b R1 x.
  by move=> hx; apply: hBoBc; apply: lt_trans hx _; exact: lt_trans hr2R0 hR0R1.
have hr2rho : r2 < rho by exact: lt_trans hr2R0 (lt_trans hR0R1 hR1rho).
have hBor2rho x : Bo b r2 x -> Bo b rho x by move=> hx; exact: lt_trans hx _.
have [hw1 [_ hconv]] : norm_class GX GY (Bo b r2) (fun x => D U f x (e i)) 1%N
    /\ is_holder_bound (Bo b r2)
      (D (Bo b r2) (fun x => D U f x (e i)) : T -> TH) delta
      (@regularity_step_bound R m c M Gamma0 delta r2 R0 R1 S sigma0 sigma1)
    /\ elliptic_compact_uniform_limit_on (Bo b r2)
      (fun n => (D (Bo b r2) (difference_quotient f i (tn n)) : T -> TH))
      (D (Bo b r2) (fun x => D U f x (e i)) : T -> TH).
  apply: (@regularity_difference_quotient_limit R m k c M delta eps0 Gamma0
    (fun n => regularity_q2_coefficient V G U f i (tn n))
    (fun n => Sd (tn n)) (fun n => difference_quotient f i (tn n))
    (fun x => D U f x (e i)) b r2 R0 R1 (alpha 3%N * Kp) S sigma0 sigma1)
    => //.
  - exact: ltW.
  - move=> n x hx; have [ht htd] := hstep n.
    exact: hft _ ht htd x (hBoBc _ _ hx).
  - move=> n x hx; have [ht htd] := hstep n.
    exact: hSbound _ ht htd x (hBoBc _ _ hx).
  - move=> n; have [ht htd] := hstep n.
    apply: holder_constant_least_finite; split=> // x y hx hy.
    have hR0 : R0 <= R1 := ltW hR0R1.
    exact: (hSholder _ ht htd).2 x y (hBcBc _ _ x hR0 hx)
      (hBcBc _ _ y hR0 hy).
  - move=> n; have [ht htd] := hstep n.
    have hbR1 : Bc b R1 b by rewrite /metric_closed_ball /= mdistxx /R1
      mulr_ge0 // ltW.
    exact: (hAt _ ht htd b hbR1).1.
  - move=> n; have [ht htd] := hstep n.
    have hbR1 : Bc b R1 b by rewrite /metric_closed_ball /= mdistxx /R1
      mulr_ge0 // ltW.
    exact: (hAt _ ht htd b hbR1).2.
  - move=> n; have [ht htd] := hstep n; exact: hAh.
  - move=> n; have [ht htd] := hstep n; exact: hEq.
  - apply: holder_constant_class_zero (@hInt r2) hd0 _.
    apply: le_lt_trans (holder_constant_least_finite (c := hB) _) (ltry _).
    split=> // x y hx hy; rewrite !inner_metric_distanceE.
    rewrite -regularity_hom_subE.
    apply: le_trans (hilbert_hom_apply_bound _ _) _.
    rewrite regularity_coordinate_basis_norm mulr1.
    have hx' := hBoBc _ _ (hBor2rho x hx).
    have hy' := hBoBc _ _ (hBor2rho y hy).
    by have := hHB.2 x y hx' hy'; rewrite !inner_metric_distanceE.
  - move=> e0 he0.
    have hB1 : 0 < hB + 1 by rewrite ltr_wpDl.
    have [rad [hrad0 hradd]] :=
      regularity_small_radius hd0 (divr_gt0 he0 hB1).
    have [N hN] : exists N : nat, d / rad < N%:R.
      by exists (Num.Def.archi_bound (d / rad)); exact: archi_boundP
        (ltW (divr_gt0 hd hrad0)).
    exists N=> n hn x hx; have [ht htd] := hstep n.
    have hxt : Bo b (rho - tn n) x.
      change (is_true (mdist b x < rho - tn n)).
      apply: lt_trans hx _; move: htd; rewrite /r2 /d; lra.
    have hu := difference_quotient_uniform i ht (lexx _) hd0 hfrho hHrho hxt.
    rewrite (hDagree x (hBor2rho x hx)) in hu.
    apply: le_lt_trans hu _.
    have htt : tn n < rad.
      have hn2 : (0 : R) < n%:R + 2 by have := ler0n R n; clear; lra.
      rewrite /tn ltr_pdivrMr //.
      rewrite ltr_pdivrMr // in hN.
      have hNn : (N%:R : R) <= n%:R by rewrite ler_nat.
      have hNt := ler_wpM2r (ltW hrad0) hNn.
      rewrite mulrDr; clear -hN hrad0 hNt; lra.
    have hp := real_power_strict_monotone (ltW ht) htt hd0.
    rewrite hradd in hp.
    apply: le_lt_trans (ler_wpM2l hB0 (ltW hp)) _.
    rewrite mulrA ltr_pdivrMr //.
    by rewrite mulrDr mulr1 [hB * e0]mulrC ltrDl.
split=> //.
(* the closure lemma *)
have hN0 (a w : TH) : NH a <= NH w + mdist a w.
  rewrite inner_metric_distanceE.
  have := inner_norm_triangle hH w (a - w).
  by rewrite addrCA subrr addr0.
have hrrr2' x : Bc b rr x -> Bo b r2 x.
  by rewrite /metric_closed_ball /metric_open_ball /= => hx;
    exact: le_lt_trans hx hrrr2.
have hlimC : (@ho_scaled_norm R T TH NH
    (D (Bo b r2) (fun x => D U f x (e i)) : T -> TH)
    (Bc b rr) tau delta <= C%:E)%E.
  apply: (@ho_scaled_norm_pointwise_limit R T TH NH hN0
    (fun n => (D (Bo b R1) (difference_quotient f i (tn n)) : T -> TH)))
    => // x hx e0 he0.
  have hx2 := hrrr2' x hx.
  have hc1 : compact [set x] by exact: compact_set1.
  have [n0 _ hn0] := hconv [set x] hc1 (fun y (hy : y = x) =>
    eq_ind_r _ hx2 hy) e0 he0.
  exists n0=> n hn.
  have hsub : Bo b r2 `<=` Bo b R1.
    by move=> y hy; apply: lt_trans hy _; exact: lt_trans hr2R0 hR0R1.
  rewrite -(current_map_differential_open_subset (hgc n) hsub (hInt r2 x hx2)).
  exact: hn0 n hn x erefl.
(* the weight rho = 8 tau *)
have hrrb : Bc b rr b by rewrite /metric_closed_ball /= mdistxx ltW.
have h18 : (1 : R) <= 8 by lra.
have h8 : real_power rho delta <= 8 * real_power tau delta.
  have -> : rho = 8 * tau by rewrite htau; field.
  have h80 : (0 : R) <= 8 by lra.
  rewrite real_power_product; [|exact: h80|exact: ltW].
  apply: ler_wpM2r; first exact: real_power_nonnegative.
  have := real_power_exponent_order_above_one h18 (ltW hd1).
  by rewrite real_power_one_exponent.
have hW := @ho_scaled_norm_weight R T TH NH
  (D (Bo b r2) (fun x => D U f x (e i)) : T -> TH) (Bc b rr) tau rho delta 8
  b (fun w => inner_norm_nonnegative hH w) hrrb h18 h8.
apply: le_trans hW _.
apply: le_trans (lee_wpmul2l _ hlimC) _; first by rewrite lee_fin; lra.
rewrite -EFinM lee_fin.
(* the arithmetic of MK2 (eq:ho:PQ) and (eq:ho:F2) *)
set L := Lam * (1 + E).
have hE0 : 0 <= E by apply: le_trans hSE.
have hLE : Lam <= L.
  by rewrite /L -[X in X <= _]mulr1; apply: ler_wpM2l; lra.
have hL1 : 1 <= L by apply: le_trans hLE.
have hEL : E <= L by rewrite /L -[E]mul1r; apply: ler_pM=> //; lra.
have hPtau : real_power tau delta <= real_power rho delta.
  by apply: real_power_monotone hd0; [exact: ltW|rewrite htau; lra].
have hrS : rho * (1 + S) <= L.
  by rewrite /L; apply: ler_pM=> //; [exact: ltW|lra].
have hKL : real_power rho delta * Kp <= 3 * L.
  apply: le_trans (ler_wpM2l hPr0 hKpK) _; apply: le_trans hKs _.
  lra.
have hs0L : sigma0 <= 2 * L.
  have h1 : alpha 1%N <= L by apply: le_trans (hLa 1%N isT) hLE.
  have h2 : alpha 2%N * (1 + S) <= L.
    by rewrite /L; apply: ler_pM=> //; [exact: hLa|lra].
  rewrite /sigma0; lra.
have hs1L : real_power tau delta * sigma1 <= 7 * L ^+ 2.
  apply: le_trans (ler_wpM2r hs10 hPtau) _.
  have hA2 : alpha 2%N <= L by apply: le_trans (hLa 2%N isT) hLE.
  have hA3S : alpha 3%N * (1 + S) <= L.
    by rewrite /L; apply: ler_pM=> //; [exact: hLa|lra].
  have e1 : real_power rho delta * sigma1 =
      alpha 2%N * (real_power rho delta * Kp) +
      alpha 3%N * (1 + S) * (real_power rho delta * Kp) +
      alpha 2%N * (real_power rho delta * hB) by rewrite /sigma1; ring.
  have hKp1 : 0 <= real_power rho delta * Kp by rewrite mulr_ge0.
  have hB1 : 0 <= real_power rho delta * hB by rewrite mulr_ge0.
  have t1 : alpha 2%N * (real_power rho delta * Kp) <= L * (3 * L).
    exact: ler_pM.
  have t2 : alpha 3%N * (1 + S) * (real_power rho delta * Kp) <=
      L * (3 * L) by apply: ler_pM=> //; rewrite mulr_ge0.
  have t3 : alpha 2%N * (real_power rho delta * hB) <= L * L.
    by apply: ler_pM=> //; lra.
  rewrite e1 expr2; lra.
have hrhoL : rho <= L by apply: le_trans hLrho hLE.
have hinv : tau^-1 = 8 / rho by rewrite htau invf_div.
rewrite /C hinv; apply: ho_q2_arithmetic=> //.
- exact: ltW.
- exact: le_trans hSE hEL.
- exact: mulr_ge0 (real_power_nonnegative _ _) hs10.
Qed.
End HoQ2Estimate.
