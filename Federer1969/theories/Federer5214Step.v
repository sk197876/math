(** Federer (1969), 5.2.14, pp. 552–554: the main step of the proof.
    Under the hypotheses of 5.2.14, with |Df|_{b,R} finite and with a
    real number mu bounding (R - t)^(m/2+delta) h_delta[Df|B(b,t)] for
    0 < t < R, the coefficients are frozen at b, 5.2.13 is applied to
    eta = zeta + Omega - Omega(b) on U(b,rho), and 5.2.5, 5.2.6 are
    applied to the A(b) harmonic map (f - F)|U(b,rho). The result is
    the inequality
    (R - r)^(m/2+delta) h_delta[Df|B(b,r)] <=
      mu / 2 + Delta_6 |Df|_{b,R} + Delta_7 R^(m/2+delta) h_delta(Omega)
    for 0 < r < R. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerProductLaws
  InnerNorm InnerMetric InnerNormInequalities LinearBasis
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts HomSpaceNormTopology HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormClassZeroArithmetic CoveringFamilyUP
  MetricClosedBalls CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm MeasureUP MeasureRestriction MeasurableFunctionUP
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  SummableRealArithmetic PartialFunctionUP PartialFunctionBasic
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower
  RealPowerHalfNatural RealPowerNaturalHausdorff RealPowerSuccessor
  RealPowerContinuity HolderConstant EllipticL2
  EllipticSystemForms EllipticEnergyComparison ConstantEllipticHarmonic
  EllipticTestExtension EllipticTestGradient EllipticInwardBalls
  HarmonicHolderCoefficients FrozenSystemStatements HarmonicGradientHolderHom
  ClassOneWeakHarmonic HolderConstantCalculus BallL2Comparisons
  FrozenCoefficientRemainder FrozenTestIntegrals Federer5214Constants
  Federer5214Lemmas.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer5214Step.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Local Notation sa := (Num.sqrt alpha).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).

Variables (c M delta gamma : R).
Hypotheses (hc : 0 < c) (hcM : c <= M) (hd0 : 0 < delta) (hd1 : delta < 1).
Hypothesis hgam : @federer_5_2_13_property R m k c M delta gamma.
Local Notation s := (m%:R / 2 + delta).
Local Notation g1 := (@federer_5_2_14_gamma1 R gamma).
Local Notation D1 := (@federer_5_2_14_Delta1 R m).
Local Notation D2 := (@federer_5_2_14_Delta2 R m).
Local Notation eps := (@federer_5_2_14_epsilon R m delta gamma).
Local Notation D3 := (@federer_5_2_14_Delta3 R m c M).
Local Notation cc := (2 ^+ m.+1 / c).

Variables (b : T) (R0 : R) (f : X -> Y) (Om : X -> H)
  (A : X -> S_m H R^o 2) (hO hA L mu0 r : R).
Local Notation Df := (D (U b R0) f).
Hypotheses (hR0 : 0 < R0) (hf : norm_class GX GY (U b R0) f 1%N)
  (hDfin : (holder_constant (U b R0) (Df : T -> TH) delta < +oo)%E)
  (hOm : holder_constant (B b R0) (Om : T -> TH) delta = hO%:E)
  (hAeps : real_power R0 delta * hA <= eps)
  (hAb : elliptic_coefficient_holder_bound (B b R0) A delta hA)
  (hEll : is_strong_ellipticity_bound (A b) c)
  (hAM : (symmetric_operator_norm GH.1 NS (A b) <= M%:E)%E)
  (hEq : forall theta : X -> Y,
    is_elliptic_system_test (U b R0) theta ->
    exists a : R,
      is_elliptic_energy (U b R0) A Df (D (U b R0) theta) a /\
      elliptic_ball_l2_pairing Q b R0 (Ht Om) (Ht (D (U b R0) theta)) a%:E)
  (hL : elliptic_ball_l2_norm b R0 (Ht Df) = L%:E) (hmu0 : 0 <= mu0)
  (hmu : forall t, 0 < t -> t < R0 ->
    ((real_power (R0 - t) s)%:E *
      holder_constant (B b t) (Df : T -> TH) delta <= mu0%:E)%E)
  (hr : 0 < r) (hrR : r < R0).

Let d := (R0 - r) / 3.
Let rho := r + d.

Let hdpos : 0 < d.
Proof. by rewrite /d divr_gt0 // subr_gt0. Qed.

Let h3d : R0 - r = 3 * d.
Proof. by rewrite /d mulrC divfK // pnatr_eq0. Qed.

Let hrho : 0 < rho.
Proof. by rewrite /rho addr_gt0. Qed.

Let hR0rho : R0 - rho = 2 * d.
Proof. by rewrite /rho; move: h3d hdpos; lra. Qed.

Let hrhor : rho - r = d.
Proof. by rewrite /rho; move: h3d hdpos; lra. Qed.

Let hrrho : r < rho.
Proof. by rewrite /rho; move: h3d hdpos; lra. Qed.

Let hrhoR : rho < R0.
Proof. by rewrite /rho; move: h3d hdpos; lra. Qed.

Let hR0d : R0 - (R0 - d) = d.
Proof. by ring. Qed.

Let hdR0 : 0 < R0 - d.
Proof. by move: h3d hdpos hr; lra. Qed.

Let hR0dR : R0 - d < R0.
Proof. by move: h3d hdpos hr; lra. Qed.

Let hrhod : rho + d = R0 - d.
Proof. by rewrite /rho; move: h3d hdpos; lra. Qed.

Let h2dR0 : 2 * d <= R0.
Proof. by move: h3d hdpos hr; lra. Qed.

Let hs : 0 < s.
Proof. by rewrite ltr_wpDl // divr_ge0 // ler0n. Qed.

Let hsa : 0 < sa.
Proof. by rewrite sqrtr_gt0; exact: (euclidean_unit_ball_volumeE R m).2. Qed.

Let hInt t : forall x, U b t x -> norm_domain_interior NX (U b t) x.
Proof. exact: elliptic_euclidean_ball_interior. Qed.

Let hOpenClosed t : U b t `<=` B b t.
Proof. by move=> x hx; exact: ltW. Qed.

Let hClosedOpen t t' : t < t' -> B b t `<=` U b t'.
Proof. by move=> htt x hx; exact: le_lt_trans hx htt. Qed.

Let hOpenOpen t t' : t <= t' -> U b t `<=` U b t'.
Proof. by move=> htt x hx; exact: lt_le_trans hx htt. Qed.

Let hDf0 : norm_class_zero NX NH (U b R0) Df.
Proof. exact: elliptic_gradient_hilbert_continuous hf. Qed.

Let hDfMeas {x : T} {t : R} : U x t `<=` U b R0 ->
  is_measure_measurable_function
    (measure_restrict mu (U x t)) (Ht Df).
Proof. by move=> hsub; exact: elliptic_ball_l2_from_class_zero hsub hDf0. Qed.

Let hDfMeasR0 : is_measure_measurable_function
  (measure_restrict mu (U b R0)) (Ht Df).
Proof. by apply: hDfMeas=> x hx. Qed.

Let hL0 : 0 <= L.
Proof.
have hn := measure_restrict_is_measure hm (U b R0).
have h := elliptic_l2_norm_nonnegative hn hDfMeasR0.
have hL' := hL; rewrite /elliptic_ball_l2_norm in hL'.
by move: h; rewrite hL' lee_fin.
Qed.

Let hDfBall t : t <= R0 ->
  exists l, elliptic_ball_l2_norm b t (Ht Df) = l%:E /\ 0 <= l /\ l <= L.
Proof.
move=> ht.
apply: elliptic_ball_l2_finite; first exact: hDfMeas (hOpenOpen ht).
rewrite -hL; apply: elliptic_ball_l2_inclusion (hOpenOpen ht) _.
exact: hDfMeasR0.
Qed.

Let hDfHolder t : t < R0 ->
  exists h, holder_constant (B b t) (Df : T -> TH) delta = h%:E /\
    is_holder_bound (B b t) (Df : T -> TH) delta h.
Proof.
move=> ht.
have hle := holder_constant_subset (Df : T -> TH) delta (hClosedOpen ht).
have [hH hE] := holder_constant_finite_value (le_lt_trans hle hDfin).
by exists (fine (holder_constant (B b t) (Df : T -> TH) delta)).
Qed.

(** The bound |Df(x)| <= d^(-m/2) (alpha(m)^(-1/2) |Df|_{b,R} + mu)
    for x in B(b,rho), Federer 5.2.14, p. 553. *)
Let hS1 x : B b rho x ->
  NH (Df x) <= (L / sa + mu0) / real_power d (m%:R / 2).
Proof.
move=> hx.
have [h [hh hH]] := hDfHolder hR0dR.
have hmuR := hmu hdR0 hR0dR.
rewrite hR0d hh -EFinM lee_fin in hmuR.
have hxS : B b (R0 - d) x by apply: le_trans hx _; move: hrhod hdpos; lra.
have hsub : U x d `<=` B b (R0 - d).
  move=> y hy; apply: ltW.
  apply: le_lt_trans (metric_triangle b x y) _.
  by rewrite -hrhod; exact: ler_ltD hx hy.
have hsubR0 : U x d `<=` U b R0 := subset_trans hsub (hClosedOpen hR0dR).
have hLx : (elliptic_ball_l2_norm x d (Ht Df) <= L%:E)%E.
  rewrite -hL; apply: elliptic_ball_l2_inclusion hsubR0 _.
  exact: hDfMeasR0.
have hP := elliptic_ball_pointwise_bound hdpos hd0 hxS hsub hH
  (hDfMeas hsubR0) hLx.
apply: le_trans hP _.
have hq : 0 < real_power d (m%:R / 2) := real_power_strictly_positive _ hdpos.
rewrite elliptic_ball_root_volume // mulrDl invfM mulrA.
rewrite lerD2l ler_pdivlMr // -mulrA (mulrC (real_power d delta)).
rewrite -real_power_add_exponents_positive // mulrC.
exact: hmuR.
Qed.

(** The bound h_delta[Df|B(b,rho)] <= (2d)^(-m/2-delta) mu, Federer
    5.2.14, p. 553. *)
Let hS2 : (holder_constant (B b rho) (Df : T -> TH) delta <=
  (mu0 / real_power (2 * d) s)%:E)%E.
Proof.
have [h [hh _]] := hDfHolder hrhoR.
have := hmu hrho hrhoR.
rewrite hR0rho hh -EFinM !lee_fin=> hm'.
have hp : 0 < real_power (2 * d) s.
  by apply: real_power_strictly_positive; rewrite mulr_gt0.
by rewrite ler_pdivlMr // mulrC.
Qed.

Let hAcentre x : B b R0 x ->
  (symmetric_operator_norm GH.1 NS (A b - A x)%R <= eps%:E)%E.
Proof.
move=> hx.
have hb : B b R0 b by rewrite /metric_closed_ball /= mdistxx ltW.
apply: le_trans (hAb.2 b x hb hx) _.
rewrite lee_fin; apply: le_trans hAeps.
rewrite [real_power R0 delta * hA]mulrC; apply: ler_wpM2l; first exact: hAb.1.
exact: real_power_monotone (mdist_ge0 _ _) hx hd0.
Qed.

Let zeta := frozen_remainder A b Df.

(** The bound h_delta[zeta|B(b,rho)] <=
    (2d)^(-m/2-delta) epsilon (Delta_1 |Df|_{b,R} + Delta_2 mu),
    Federer 5.2.14, p. 553. *)
Let hS3 : (holder_constant (B b rho) (zeta : T -> TH) delta <=
  (eps * (D1 * L + D2 * mu0) / real_power (2 * d) s)%:E)%E.
Proof.
have hp2 : 0 < real_power (2 : R) (m%:R / 2).
  by apply: real_power_strictly_positive; rewrite ltr0n.
have hq : 0 < real_power d (m%:R / 2) := real_power_strictly_positive _ hdpos.
have ht : 0 < real_power (2 * d) delta.
  by apply: real_power_strictly_positive; rewrite mulr_gt0.
have h2dpos : 0 < 2 * d := mulr_gt0 (ltr0Sn R 1) hdpos.
have h2d : real_power (2 * d) s = real_power 2 (m%:R / 2) *
    real_power d (m%:R / 2) * real_power (2 * d) delta.
  rewrite (real_power_add_exponents_positive _ _ h2dpos).
  by rewrite real_power_product // ltW.
have heps0 : 0 <= eps.
  rewrite /federer_5_2_14_epsilon invr_ge0 !mulr_ge0 // ?real_power_nonnegative
    //; last by rewrite addr_ge0 // real_power_nonnegative.
  by rewrite /federer_5_2_14_gamma1 le_max ler01 orbT.
have [hDb hDbB] := holder_constant_finite_bound hS2.
apply: holder_constant_least_finite; split.
  rewrite h2d; apply: mulr_ge0; last by rewrite invr_ge0 !mulr_ge0 // ltW.
  apply: mulr_ge0=> //; apply: addr_ge0; apply: mulr_ge0=> //.
  - by rewrite /federer_5_2_14_Delta1 divr_ge0 // ?real_power_nonnegative
      // ltW.
  - by rewrite /federer_5_2_14_Delta2 addr_ge0 // real_power_nonnegative.
move=> x u hx hu.
have hxR : B b R0 x := le_trans hx (ltW hrhoR).
have huR : B b R0 u := le_trans hu (ltW hrhoR).
have hM1 := hAb.2 u x huR hxR.
have hM2 := hAcentre huR.
have hZ := frozen_remainder_difference Df hM1 hM2.
rewrite (metric_sym u x) in hZ; rewrite inner_metric_distanceE.
apply: le_trans hZ _.
have hN2 := hDbB x u hx hu.
rewrite inner_metric_distanceE in hN2.
rewrite h2d.
apply: (federer_5_2_14_zeta_arithmetic ht hq hp2 hsa) => //.
- exact: real_power_nonnegative.
- exact: hAb.1.
- exact: inner_norm_nonnegative.
- apply: le_trans hAeps; rewrite ![_ * hA]mulrC.
  apply: ler_wpM2l; first exact: hAb.1.
  apply: real_power_monotone=> //; first by rewrite mulr_ge0 // ltW.
- exact: hS1.
- by rewrite -h2d.
Qed.
Let hEps0 : 0 <= eps.
Proof.
rewrite /federer_5_2_14_epsilon invr_ge0 !mulr_ge0 // ?real_power_nonnegative
  //; last by rewrite addr_ge0 // real_power_nonnegative.
by rewrite /federer_5_2_14_gamma1 le_max ler01 orbT.
Qed.

Let hG1 : 0 < g1.
Proof.
by rewrite /federer_5_2_14_gamma1 lt_max ltr01 orbT.
Qed.

Let hZetaClass : norm_class_zero NX NH (U b rho) zeta.
Proof.
apply: (holder_constant_class_zero (hB := hH) (hC := hX) (@hInt rho) hd0).
apply: le_lt_trans (holder_constant_subset (zeta : T -> TH) delta
  (@hOpenClosed rho)) _.
exact: le_lt_trans hS3 (ltry _).
Qed.

(** The bound |zeta|_{b,rho} <= epsilon |Df|_{b,R}, Federer 5.2.14,
    p. 553. *)
Let hZetaL2 : (elliptic_ball_l2_norm b rho (Ht zeta) <= (eps * L)%:E)%E.
Proof.
have [g [hg [_ hgL]]] := hDfBall (ltW hrhoR).
have hZm := elliptic_ball_l2_from_class_zero (fun x hx => hx) hZetaClass.
have hDm := hDfMeas (hOpenOpen (ltW hrhoR)).
have h := elliptic_ball_l2_dominated hEps0 hZm hDm hg (fun x hx =>
  frozen_remainder_norm Df (hAcentre (le_trans (ltW hx) (ltW hrhoR)))).
apply: le_trans h _; rewrite lee_fin.
by apply: ler_wpM2l.
Qed.

Let Om' := fun x => Om x - Om b.

Let hOmBound : is_holder_bound (B b R0) (Om : T -> TH) delta hO.
Proof. by apply: holder_constant_finite_bound; rewrite hOm. Qed.

Let hO0 : 0 <= hO.
Proof. exact: hOmBound.1. Qed.

Let hOm'C : (holder_constant (B b rho) (Om' : T -> TH) delta <= hO%:E)%E.
Proof.
have -> : holder_constant (B b rho) (Om' : T -> TH) delta =
    holder_constant (B b rho) (Om : T -> TH) delta.
  exact: holder_constant_shift.
rewrite -hOm; apply: holder_constant_subset=> x hx.
exact: le_trans hx (ltW hrhoR).
Qed.

Let hOm'Class : norm_class_zero NX NH (U b rho) Om'.
Proof.
apply: (holder_constant_class_zero (hB := hH) (hC := hX) (@hInt rho) hd0).
apply: le_lt_trans (holder_constant_subset (Om' : T -> TH) delta
  (@hOpenClosed rho)) _.
exact: le_lt_trans hOm'C (ltry _).
Qed.

Let hOm'Point x : U b rho x -> NH (Om' x) <= hO * real_power R0 delta.
Proof.
move=> hx.
have hxR : B b R0 x := le_trans (ltW hx) (ltW hrhoR).
have hbR : B b R0 b by rewrite /metric_closed_ball /= mdistxx ltW.
have h := hOmBound.2 x b hxR hbR.
rewrite inner_metric_distanceE metric_sym in h.
apply: le_trans h _; apply: ler_wpM2l=> //.
exact: real_power_monotone (mdist_ge0 _ _) hxR hd0.
Qed.

(** The bound |Omega - Omega(b)|_{b,rho} <=
    alpha(m)^(1/2) R^(m/2+delta) h_delta(Omega), Federer 5.2.14,
    p. 553. *)
Let hOm'L2 : (elliptic_ball_l2_norm b rho (Ht Om') <=
  (sa * real_power R0 s * hO)%:E)%E.
Proof.
have hc0 : 0 <= hO * real_power R0 delta.
  exact: mulr_ge0 hO0 (real_power_nonnegative _ _).
have hOmm := elliptic_ball_l2_from_class_zero (fun x hx => hx) hOm'Class.
have h := elliptic_ball_l2_constant_bound hrho hc0 hOmm hOm'Point.
apply: le_trans h _; rewrite lee_fin.
have ha : 0 <= alpha := ltW (euclidean_unit_ball_volumeE R m).2.
have hsq : Num.sqrt (alpha * rho ^+ m) <= sa * real_power R0 (m%:R / 2).
  rewrite -elliptic_ball_root_volume // ler_sqrt; last first.
    by rewrite mulr_ge0 // exprn_ge0 // ltW.
  apply: ler_wpM2l=> //.
  have h1 := ltW hrho; have h2 := ltW hR0; have h3 := ltW hrhoR.
  by apply: lerXn2r; rewrite ?nnegrE.
rewrite (real_power_add_exponents_positive _ _ hR0).
have h1 := ler_wpM2l hc0 hsq.
apply: le_trans h1 _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Let eta := fun x => zeta x + Om' x.
Let hz := eps * (D1 * L + D2 * mu0) / real_power (2 * d) s.

Let hEtaC : (holder_constant (B b rho) (eta : T -> TH) delta <=
  (hz + hO)%:E)%E.
Proof.
apply: le_trans (holder_constant_add (B b rho) (zeta : T -> TH)
  (Om' : T -> TH) delta) _.
by rewrite EFinD; exact: leeD hS3 hOm'C.
Qed.

Let hEtaFin : (holder_constant (B b rho) (eta : T -> TH) delta < +oo)%E.
Proof. exact: le_lt_trans hEtaC (ltry _). Qed.

Let hEtaClass : norm_class_zero NX NH (U b rho) eta.
Proof. have h := norm_class_zero_add GH hZetaClass hOm'Class; exact h. Qed.

(** The bound
    |eta|_{b,rho} <= epsilon |Df|_{b,R} +
      alpha(m)^(1/2) R^(m/2+delta) h_delta(Omega),
    Federer 5.2.14, p. 553. *)
Let hEtaL2 : (elliptic_ball_l2_norm b rho (Ht eta) <=
  (eps * L + sa * real_power R0 s * hO)%:E)%E.
Proof.
have [n [u hu]] := hom_space_finite_basis (@coordinate_basisP R m)
  (@coordinate_basisP R k).
have hZm := elliptic_ball_l2_from_class_zero (fun x hx => hx) hZetaClass.
have hOmm := elliptic_ball_l2_from_class_zero (fun x hx => hx) hOm'Class.
have hEm := elliptic_ball_l2_from_class_zero (fun x hx => hx) hEtaClass.
have [z [hz' [_ hzL]]] := elliptic_ball_l2_finite hZm hZetaL2.
have [o [ho [_ hoL]]] := elliptic_ball_l2_finite hOmm hOm'L2.
have h := elliptic_ball_l2_add hu hZm hOmm hEm hz' ho.
apply: le_trans h _; rewrite lee_fin.
exact: lerD hzL hoL.
Qed.

Section WithSolution.
Variable F : X -> Y.
Local Notation DF := (D setT F).
Local Notation V := (U b rho).
Hypotheses (hF1 : norm_class GX GY setT F 1%N)
  (hFhol : (holder_constant setT (DF : T -> TH) delta <=
    gamma%:E * holder_constant (B b rho) (eta : T -> TH) delta)%E)
  (hFl2 : (elliptic_l2_norm mu (Ht DF) <=
    (2 ^+ m.+1 / c)%:E * elliptic_ball_l2_norm b rho (Ht eta))%E)
  (hFeq : forall theta : X -> Y,
    is_elliptic_system_test V theta ->
    exists a : R,
      is_elliptic_energy V (fun _ => A b) DF (D V theta) a /\
      elliptic_ball_l2_pairing Q b rho (Ht eta) (Ht (D V theta)) a%:E).

Let hFC : (holder_constant setT (DF : T -> TH) delta <=
  (g1 * (hz + hO))%:E)%E.
Proof.
apply: le_trans hFhol _.
have h0 := holder_constant_nonnegative (B b rho) (eta : T -> TH) delta.
have hg : (gamma%:E <= g1%:E)%E.
  by rewrite lee_fin /federer_5_2_14_gamma1 le_max lexx.
apply: (@le_trans _ _ (g1%:E *
  holder_constant (B b rho) (eta : T -> TH) delta)%E).
  by apply: lee_wpmul2r.
by rewrite EFinM; apply: lee_wpmul2l=> //; rewrite lee_fin ltW.
Qed.

Let hFbound : is_holder_bound setT (DF : T -> TH) delta (g1 * (hz + hO)).
Proof. exact: holder_constant_finite_bound hFC. Qed.

Let hDF0 : norm_class_zero NX NH setT DF.
Proof. exact: elliptic_gradient_hilbert_continuous hF1. Qed.

(** The bound |DF|_{b,rho} <= 2^(m+1) c^(-1) |eta|_{b,rho}, from
    5.2.13, p. 551, as used in Federer 5.2.14, p. 553. *)
Let hDFball : (elliptic_ball_l2_norm b rho (Ht DF) <=
  (cc * (eps * L + sa * real_power R0 s * hO))%:E)%E.
Proof.
apply: elliptic_ball_le_whole (elliptic_whole_l2_from_class_zero hDF0) _.
apply: le_trans hFl2 _.
rewrite [X in (_ <= X)%E]EFinM; apply: lee_wpmul2l; last exact: hEtaL2.
by rewrite lee_fin divr_ge0 // ?exprn_ge0 // ltW.
Qed.

Let gr := fun x => f x - F x.

Let hgr1 : norm_class GX GY V gr 1%N.
Proof.
exact: elliptic_difference_class_one (hOpenOpen (ltW hrhoR)) (@hInt rho) hf hF1.
Qed.

Let hDgr x : V x -> D V gr x = Df x - DF x.
Proof.
exact: elliptic_difference_differential (hOpenOpen (ltW hrhoR)) (@hInt rho)
  hf hF1.
Qed.

Let Sg := (L / sa + mu0) / real_power d (m%:R / 2) +
  (NH (DF b) + g1 * (hz + hO) * real_power rho delta).

Let hgrBound x : V x -> NH (D V gr x) <= Sg.
Proof.
move=> hx; rewrite hDgr //.
have hxB : B b rho x := ltW hx.
have h1 := hS1 hxB.
have hDFx : NH (DF x) <= NH (DF b) + g1 * (hz + hO) * real_power rho delta.
  have h := hFbound.2 x b Logic.I Logic.I.
  rewrite inner_metric_distanceE in h.
  have hT := inner_norm_triangle hH (DF x - DF b) (DF b).
  rewrite subrK in hT.
  apply: le_trans hT _; rewrite addrC; apply: lerD=> //.
  apply: le_trans h _; apply: ler_wpM2l; first exact: hFbound.1.
  apply: real_power_monotone (mdist_ge0 _ _) _ hd0.
  by rewrite metric_sym; exact: ltW.
have hT := inner_norm_triangle hH (Df x) (- DF x).
rewrite inner_normN in hT.
apply: le_trans hT _.
exact: lerD h1 hDFx.
Qed.

Let hSg0 : 0 <= Sg.
Proof.
have hb : V b by rewrite /metric_open_ball /= mdistxx.
exact: le_trans (inner_norm_nonnegative hH _) (hgrBound hb).
Qed.

(** The map g = (f - F)|U(b,rho) satisfies the homogeneous weak
    equation with the constant coefficients A(b), Federer 5.2.14,
    p. 553. *)
Let hWeak th : is_elliptic_system_test V th ->
  is_elliptic_energy V (fun _ => A b) (D V gr) (D V th) 0.
Proof.
move=> hT.
have hVR0 := hOpenOpen (ltW hrhoR).
have hT0 := elliptic_test_enlarge hVR0 (@hInt R0) hT.
have [a [hE1 hP1]] := hEq hT0.
have [a' [hE3 hP4]] := hFeq hT.
have hI1 := (elliptic_test_total_integral
  (Phi := fun x v => elliptic_form_value (A x) (Df x) v) a%:E hT hVR0
  (@hInt R0) (fun x => bil0r (elliptic_form_symmetric_bilinear (A x)).1
  (Df x))).1 hE1.
have hP1' := (elliptic_ball_pairing_subset_integral Om (D (U b R0) th) b R0
  a%:E).1 hP1.
have hI2 := (elliptic_test_total_integral (Phi := fun x v => Q (Om x) v)
  a%:E hT hVR0 (@hInt R0) (fun x => bil0r (inner_bilinear hH) (Om x))).1
  hP1'.
have hI3 := (elliptic_test_total_integral
  (Phi := fun x v => elliptic_form_value (A b) (DF x) v) a'%:E hT
  (fun x hx => hx) (@hInt rho)
  (fun x => bil0r (elliptic_form_symmetric_bilinear (A b)).1 (DF x))).1 hE3.
have hP4' := (elliptic_ball_pairing_subset_integral eta (D V th) b rho
  a'%:E).1 hP4.
have hI4 := (elliptic_test_total_integral (Phi := fun x v => Q (eta x) v)
  a'%:E hT (fun x hx => hx) (@hInt rho)
  (fun x => bil0r (inner_bilinear hH) (eta x))).1 hP4'.
have hI5 := elliptic_constant_divergence_zero (Om b) hT.
have hC := real_total_integral_subtract hm (real_total_integral_add hm
  (real_total_integral_subtract hm (real_total_integral_add hm hI4 hI1)
  hI2) hI5) hI3.
rewrite (_ : a' + a - a + 0 - a' = 0) in hC; last by ring.
apply: (elliptic_test_total_integral
  (Phi := fun x v => elliptic_form_value (A b) (D V gr x) v) 0%:E hT
  (fun x hx => hx) (@hInt rho)
  (fun x => bil0r (elliptic_form_symmetric_bilinear (A b)).1 _)).2.
set Dt := D setT th.
suff hE : (fun x => elliptic_form_value (A b) (D V gr x) (Dt x)) =
  (fun x => Q (eta x) (Dt x) + elliptic_form_value (A x) (Df x) (Dt x) -
    Q (Om x) (Dt x) + Q (Om b) (Dt x) -
    elliptic_form_value (A b) (DF x) (Dt x)).
  by rewrite hE; exact: hC.
apply: funext=> x.
have hBb := (elliptic_form_symmetric_bilinear (A b)).1.
have hBx := (elliptic_form_symmetric_bilinear (A x)).1.
have hQ := inner_bilinear hH.
case: (pselect (V x))=> hx.
  rewrite hDgr // /eta /zeta /Om' (bilDl hQ) (bilBl hQ) frozen_remainderE.
  by rewrite elliptic_form_value_sub (bilBl hBb); ring.
have -> : Dt x = 0 := (elliptic_test_restricted_gradient hT).2 x hx.
by rewrite !(bil0r hQ) !(bil0r hBb) (bil0r hBx); ring.
Qed.

Let hHarm : is_constant_elliptic_harmonic V (A b) gr.
Proof.
exact: (elliptic_class_one_weak_harmonic hgr1 hrho (ex_intro _ c hEll) hSg0
  hgrBound hWeak).
Qed.

(** The bound
    h_delta[Dg|B(b,r)] <= Delta_3 (rho - r)^(-m/2-delta) |Dg|_{b,rho}
    by 5.2.5, p. 538, with |Dg|_{b,rho} <= |Df|_{b,R} + |DF|_{b,rho},
    Federer 5.2.14, p. 553. *)
Let hcDg : (holder_constant (B b r) (D V gr : T -> TH) delta <=
  (D3 * (real_power d s)^-1 *
    (L + cc * (eps * L + sa * real_power R0 s * hO)))%:E)%E.
Proof.
have hN : (m < m.+1 + m.+1)%N by rewrite addSn ltnS leq_addr.
have h := harmonic_gradient_holder_bound hN hr hrrho hd0 (ltW hd1) hcM hAM
  hEll hHarm (fun x hx => hx).
rewrite hrhor -opprD real_power_negative_exponent // in h.
apply: le_trans h _.
have hDgL2 : (elliptic_ball_l2_norm b rho (Ht (D V gr)) <=
    (L + cc * (eps * L + sa * real_power R0 s * hO))%:E)%E.
  have [n [u hu]] := hom_space_finite_basis (@coordinate_basisP R m)
    (@coordinate_basisP R k).
  have [g0 [hg0 [_ hg0L]]] := hDfBall (ltW hrhoR).
  have hDFm := elliptic_ball_l2_from_class_zero (W := setT) (b := b)
    (r := rho) (fun _ _ => Logic.I) hDF0.
  have [f0 [hf0 [_ hf0L]]] := elliptic_ball_l2_finite hDFm hDFball.
  have hDfV : norm_class_zero NX NH V Df.
    apply/(norm_class_zeroP GX GH).
    apply: (norm_class_open_restriction (hOpenOpen (ltW hrhoR)) (@hInt rho)).
    exact/(norm_class_zeroP GX GH).
  have hDFV : norm_class_zero NX NH V DF.
    apply/(norm_class_zeroP GX GH).
    apply: (norm_class_open_restriction (fun _ _ => Logic.I) (@hInt rho)).
    exact/(norm_class_zeroP GX GH).
  have hDgV := elliptic_gradient_hilbert_continuous hgr1.
  have h := elliptic_ball_l2_difference hu (fun x hx => hx) (@hInt rho) hDfV
    hDFV hDgV hDgr hg0 hf0.
  apply: le_trans h _; rewrite lee_fin.
  exact: lerD hg0L hf0L.
rewrite [X in (_ <= X)%E]EFinM; apply: lee_wpmul2l; last exact: hDgL2.
rewrite lee_fin; apply: mulr_ge0; last first.
  by rewrite invr_ge0 real_power_nonnegative.
apply: mulr_ge0=> //.
exact: harmonic_holder_prefactor_nonnegative (sqrtr_ge0 _).
Qed.

(** Source for [federer_5_2_14_frozen_bound]: Federer 5.2.14,
    pp. 553–554, the inequality
    (R - r)^(m/2+delta) h_delta[Df|B(b,r)] <=
      mu/2 + Delta_6 |Df|_{b,R} + Delta_7 R^(m/2+delta) h_delta(Omega)
    for a solution F of the frozen system given by 5.2.13. *)
Lemma federer_5_2_14_frozen_bound :
  ((real_power (R0 - r) s)%:E *
    holder_constant (B b r) (Df : T -> TH) delta <=
  (mu0 / 2 + @federer_5_2_14_Delta6 R m c M delta gamma * L +
    @federer_5_2_14_Delta7 R m c M delta gamma *
      (real_power R0 s * hO))%:E)%E.
Proof.
have hAgree x : B b r x -> Df x = DF x + D V gr x.
  move=> hx; rewrite hDgr; first by rewrite addrC subrK.
  exact: le_lt_trans hx hrrho.
have hc1 : (holder_constant (B b r) (Df : T -> TH) delta <=
    (g1 * (hz + hO) + D3 * (real_power d s)^-1 *
      (L + cc * (eps * L + sa * real_power R0 s * hO)))%:E)%E.
  rewrite (holder_constant_agree (f := Df : T -> TH)
    (g := fun x : T => (DF x + D V gr x : TH)) delta hAgree).
  apply: le_trans (holder_constant_add (B b r) (DF : T -> TH)
    (D V gr : T -> TH) delta) _.
  rewrite EFinD; apply: leeD; last exact: hcDg.
  apply: le_trans hFC.
  exact: holder_constant_subset (fun _ _ => Logic.I).
have hP0 : (0 <= (real_power (R0 - r) s)%:E)%E.
  by rewrite lee_fin real_power_nonnegative.
apply: le_trans (lee_wpmul2l hP0 hc1) _.
rewrite -EFinM lee_fin.
rewrite /federer_5_2_14_Delta6 /federer_5_2_14_Delta7.
rewrite /federer_5_2_14_Delta4 /federer_5_2_14_Delta5 /hz.
have h3 : (0 : R) <= 3 by rewrite ler0n.
have h2 : (0 : R) <= 2 by rewrite ler0n.
rewrite h3d (real_power_product s h3 (ltW hdpos)).
rewrite (real_power_product s h2 (ltW hdpos)).
apply: federer_5_2_14_final_arithmetic=> //.
- by apply: real_power_strictly_positive; rewrite ltr0n.
- exact: real_power_strictly_positive.
- by rewrite /federer_5_2_14_Delta2 lerDr real_power_nonnegative.
- by rewrite /federer_5_2_14_Delta1 divr_ge0 ?real_power_nonnegative ?ltW.
- rewrite /federer_5_2_14_Delta3 mulr_ge0 //.
  exact: harmonic_holder_prefactor_nonnegative (sqrtr_ge0 _).
- exact: real_power_nonnegative.
- rewrite -real_power_product //; apply: real_power_monotone=> //.
  by rewrite -natrM ler_nat.
- rewrite -(real_power_product s h3 (ltW hdpos)) -h3d.
  apply: real_power_monotone=> //; first by rewrite subr_ge0 ltW.
  by rewrite lerBlDr lerDl ltW.
Qed.
End WithSolution.

(** Source for [federer_5_2_14_step]: Federer 5.2.14, pp. 552–554,
    the inequality
    (R - r)^(m/2+delta) h_delta[Df|B(b,r)] <=
      mu/2 + Delta_6 |Df|_{b,R} + Delta_7 R^(m/2+delta) h_delta(Omega)
    obtained from 5.2.13 applied to eta = zeta + Omega - Omega(b) on
    U(b,rho), with rho = r + (R - r)/3. *)
Theorem federer_5_2_14_step :
  ((real_power (R0 - r) s)%:E *
    holder_constant (B b r) (Df : T -> TH) delta <=
  (mu0 / 2 + @federer_5_2_14_Delta6 R m c M delta gamma * L +
    @federer_5_2_14_Delta7 R m c M delta gamma *
      (real_power R0 s * hO))%:E)%E.
Proof.
have [F [hF1 [hFhol [hFl2 hFeq]]]] :=
  hgam hEll hAM hrho hEtaFin.
exact: federer_5_2_14_frozen_bound hF1 hFhol hFl2 hFeq.
Qed.
End Federer5214Step.
