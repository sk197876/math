(** MK2.tex, Theorem 6.29 [thm:ho] (homog), ll. 2844–2851, and its
    proof, ll. 3052–3060, with lem:H, ll. 2358–2478, and Federer
    (1969), 5.2.14–5.2.15, pp. 552–558: the interior estimate for a
    solution of the linearised system, when G does not depend on its
    first two variables.

    - [ho_ball_holder_data]: if g is of Hölder class 1 on U(b, rho)
      and r' < rho, then g is of class 1 on U(b, r') and
      h_delta(Dg|U(b, r')) < oo.
    - [ho_homog_coefficient]: under (i)–(vii) of thm:ho, A(x) lies in
      W(c, M) for x in B(b, rho), and if G is independent of its first
      two variables, then A is Hölder on B(b, rho) with constant
      alpha_3 h, h a Hölder constant of Df on B(b, rho); the
      variables x and f(x) do not enter.
    - [ho_homog_partial_estimate]: under (i)–(vii), with
      alpha_3 E <= eps = min(eps_0, c/4), every solution g of the
      system with coefficients A and right side Omega on U(b, rho)
      satisfies the estimate (eq:H:concl) of lem:H on the balls
      B(b, r) and U(b, r'), r < r' < rho. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  ProductInner ProductInnerPairRegularity InnerConvex GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential RealPower
  HolderConstant HolderConstantCalculus SubmanifoldCompactChartExistence
  EllipticSystemForms FrozenSystemStatements RegularityStatement
  DifferenceQuotientBasics RegularityEquationRestrict
  RegularityVectorWeakLimit RegularitySetup RegularityQ2Bounds
  RegularityLinearBallData HoStatement HoLegendre HoScaledNormLaws
  HoQualitative HoInteriorBounds HoQ2Setup HoJetPartials HoTheoremBase
  HoHomogCylinder RegularityHomColumns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoHomogBall.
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
Local Notation T := (inner_metric_space hX).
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
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation Dy := (regularity_partial hY).

(** Source for [ho_ball_holder_data]: MK2 lem:H, l. 2358, hypotheses
    on g, from the Hölder class of Federer 5.2.15(7), p. 554: the
    columns D_j g are Hölder on the compact ball B(b, r'), and
    |L| <= sum_j |L(e_j)| (Federer 1.7.9, p. 35). *)
Lemma ho_ball_holder_data (g : X -> Y) (b : T) (rho r' delta : R) :
  r' < rho -> is_holder_jet_class hY (Bo b rho) g 1 delta ->
  norm_class GX GY (Bo b r') g 1 /\
  (holder_constant (Bo b r') (D (Bo b r') g : T -> TH) delta < +oo)%E.
Proof.
move=> hr' hHC.
have [hg hfin] := regularity_holder_jet_one_partial hHC.
have hsub : Bo b r' `<=` Bo b rho by move=> x hx; exact: lt_trans hx hr'.
have hKsub : B b r' `<=` Bo b rho by move=> x hx; exact: le_lt_trans hx hr'.
have hK : compact (B b r') := @euclidean_inner_closed_ball_compact R m b r'.
split; first exact: norm_class_one_open_subset hg hsub
  (@ho_open_ball_interior R m b r').
pose h j := fine (holder_constant (B b r')
  (Dy (Bo b rho) g [:: j] : T -> TY) delta).
have hh j : is_holder_bound (B b r') (Dy (Bo b rho) g [:: j] : T -> TY)
    delta (h j).
  exact: (holder_constant_finite_value (hfin j _ hK hKsub)).1.
have hcol j x : Bo b r' x -> D (Bo b r') g x (e j) = Dy (Bo b rho) g [:: j] x.
  move=> hx; have hx' := hsub x hx.
  rewrite (ho_partial_ball_column j hg hg (fun y hy => hy) hx').
  by rewrite (current_map_differential_open_subset hg hsub
    (ho_open_ball_interior hx)).
apply: le_lt_trans (holder_constant_least_finite (c := \sum_(j < m) h j) _)
  (ltry _).
split; first by apply: sumr_ge0=> j _; exact: (hh j).1.
move=> x y hx hy; rewrite inner_metric_distanceE.
apply: le_trans (regularity_hom_norm_columns _) _.
rewrite mulr_suml; apply: ler_sum=> j _.
rewrite regularity_hom_subE !hcol //.
have := (hh j).2 x y (ltW hx) (ltW hy).
by rewrite inner_metric_distanceE.
Qed.

(** Source for [ho_homog_coefficient]: MK2 thm:ho, ll. 2905–2910, and
    (homog), proof, l. 3055: A(x) lies in W(c, M) for x in B(b, rho);
    if G is independent of its first two variables, then
    |A(x) - A(y)| <= alpha_3 |Df(x) - Df(y)|, so A is Hölder on
    B(b, rho) with constant alpha_3 h. *)
Lemma ho_homog_coefficient (c M : R) (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) (b : T)
    (rho : R) (Z : set P) (alpha : nat -> R) (h : R) :
  0 < c -> ho_hypotheses c M q V G U f delta A b rho Z alpha ->
  (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
  is_holder_bound (B b rho) (D U f : T -> TH) delta h ->
  0 <= alpha 3%N /\
  (forall x, B b rho x -> is_strong_ellipticity_bound (A x) c /\
    (symmetric_operator_norm GH.1 NS (A x) <= M%:E)%E) /\
  elliptic_coefficient_holder_bound (B b rho) A delta (alpha 3%N * h).
Proof.
move=> hc [hq [hVo [hG [hUo [hf [hfin [hUV [hEL [hA [hrho [hBU [hZV [hZc
  [hZ [hal hW]]]]]]]]]]]]]]] hcyl [hh0 hh].
have hb : B b rho b by rewrite /metric_closed_ball /= mdistxx ltW.
have hq3 : (3 <= q.+1)%N by [].
have hal3 y : Z y -> ZNG 3%N (regularity_integrand_jet V G 3%N y) <= alpha 3%N.
  by move=> hy; exact: hal.
have ha3 : 0 <= alpha 3%N.
  by apply: le_trans (hal3 _ (hZ b hb)); exact: regularity_jet_norm_nonnegative.
have hZc' : is_inner_convex Z.
  by move=> z w hz hw s hs0 hs1; apply: hZc=> //; rewrite hs0 hs1.
split=> //; split.
  move=> x hx; have [Ups [hUps hUpsE]] := hW _ (hZ x hx).
  have -> : A x = Ups.
    by apply: ho_form_ext=> sigma tau; rewrite hUpsE hA //; exact: hBU.
  exact: ho_legendre_set_bound hc hUps.
split; first exact: mulr_ge0.
move=> x y hx hy.
apply: regularity_form_distance.
  by rewrite !mulr_ge0 // real_power_nonnegative.
move=> s t; rewrite !hA; try exact: hBU.
apply: le_trans (ho_homog_second_lipschitz hG hcyl ((0, 0), s) ((0, 0), t)
  hq3 hZV hZc' ha3 hal3 (hZ y hy) (hZ x hx)) _.
rewrite !(product_second_injection_norm hXY hH) /= -opprB inner_normN.
have := hh x y hx hy; rewrite inner_metric_distanceE=> hxy.
have hs := inner_norm_nonnegative hH s; have ht := inner_norm_nonnegative hH t.
have -> : alpha 3%N * h * real_power (mdist x y) delta * NH s * NH t =
    alpha 3%N * NH s * NH t * (h * real_power (mdist x y) delta) by ring.
by apply: ler_wpM2l=> //; rewrite !mulr_ge0.
Qed.

(** Source for [ho_homog_partial_estimate]: MK2 thm:ho (homog), proof,
    ll. 3052–3070, with lem:H (eq:H:concl), l. 2393: under (i)–(vii)
    with alpha_3 E <= eps = min(eps_0, c/4), the coefficients A satisfy
    the hypotheses of lem:H on B(b, r'), r' < rho, and every solution
    g of class 1 with Hölder differential of the system with right
    side Omega on U(b, rho) satisfies
      |Dg|_(delta, B(b, r), r' - r)
        <= Gamma ((r' - r)^-1 |g|_(oo, U(b, r'))
             + |Omega|_(delta, B(b, r'), r' - r)). *)
Theorem ho_homog_partial_estimate (c M delta eps0 Gamma0 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c <= M -> 0 < delta ->
  exists Gamma : R, 0 < Gamma /\
  forall (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (E : R) (g : X -> Y) (Om : X -> H)
      (r r' g0 o : R),
    ho_hypotheses c M q V G U f delta A b rho Z alpha ->
    (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
    ho_E U f b rho delta = E%:E ->
    alpha 3%N * E <= Num.min eps0 (c / 4) ->
    0 < r -> r < r' -> r' < rho ->
    is_holder_jet_class hY (Bo b rho) g 1 delta ->
    regularity_weak_equation (Bo b rho) A Om g ->
    norm_class_zero NX NH (Bo b r') Om ->
    (forall x, Bo b r' x -> NY (g x) <= g0) ->
    (@ho_scaled_norm R T TH NH (Om : T -> TH) (B b r') (r' - r) delta
      <= o%:E)%E ->
    (@ho_scaled_norm R T TH NH (D (Bo b r') g : T -> TH) (B b r) (r' - r)
      delta <= (Gamma * ((r' - r)^-1 * g0 + o))%:E)%E.
Proof.
move=> h5214 hc hcM hd.
have [Gamma [hG hEst]] := ho_interior_estimate h5214 hc hcM hd.
exists Gamma; split=> // q V G U f A b rho Z alpha E g Om r r' g0 o hyp hcyl
  hE hsm hr hrr' hr'rho hHC hEq hOm hg0 hOmo.
have [hrho hBU] : 0 < rho /\ B b rho `<=` U.
  by case: hyp=> _ [_ [_ [_ [_ [_ [_ [_ [_ [hrho [hBU _]]]]]]]]]].
have hfin : (holder_constant [set x : T | U x] (D U f : T -> TH) delta
    < +oo)%E.
  by case: hyp=> _ [_ [_ [_ [_ [hfin _]]]]].
have [S [hB [hS0 [hB0 [_ [hHB hEe]]]]]] := ho_E_split (ltW hrho) hd hBU hfin.
have hEeq : E = S + real_power rho delta * hB.
  by move: hE; rewrite hEe=> -[].
have [ha3 [hell hAh]] := ho_homog_coefficient hc hyp hcyl hHB.
have hr' : 0 < r' := lt_trans hr hrr'.
have hBr' : B b r' `<=` B b rho.
  by move=> x hx; exact: le_trans hx (ltW hr'rho).
have hAh' : elliptic_coefficient_holder_bound (B b r') A delta
    (alpha 3%N * hB).
  have [h0 hh] := hAh; split=> // x y hx hy.
  exact: hh x y (hBr' x hx) (hBr' y hy).
have hsmall : real_power r' delta * (alpha 3%N * hB) <=
    Num.min eps0 (c / 4).
  apply: le_trans hsm.
  have hp : real_power r' delta <= real_power rho delta.
    exact: real_power_monotone (ltW hr') (ltW hr'rho) hd.
  have hpB : real_power rho delta * hB <= E.
    by rewrite hEeq lerDr.
  rewrite mulrCA; apply: ler_wpM2l=> //.
  apply: le_trans hpB; apply: ler_wpM2r=> //.
have [hcl hfinD] := ho_ball_holder_data hr'rho hHC.
have hsub : Bo b r' `<=` Bo b rho by move=> x hx; exact: lt_trans hx hr'rho.
have hEq' : regularity_weak_equation (Bo b r') A Om g.
  exact: regularity_weak_equation_restrict hsub
    (@ho_open_ball_interior R m b r') (@ho_open_ball_interior R m b rho)
    hHC.1 hEq.
have [_ hE2] := hEst A Om g b r r' (alpha 3%N * hB) hr hrr'
  (fun x hx => hell x (hBr' x hx)) hAh' hsmall hcl hfinD hOm hEq'.
apply: le_trans hE2 _.
have hsup : (ereal_sup [set (NY (g x))%:E | x in Bo b r'] <= g0%:E)%E.
  by apply: ge_ereal_sup=> _ [x hx <-]; rewrite lee_fin; exact: hg0.
rewrite EFinM EFinD EFinM; apply: lee_wpmul2l.
  by rewrite lee_fin ltW.
apply: leeD=> //; apply: lee_wpmul2l=> //.
by rewrite lee_fin invr_ge0 subr_ge0 ltW.
Qed.
End HoHomogBall.
