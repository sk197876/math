(** MK2.tex, thm:ho, proof of the case q = 2, ll. 2853–2960: the
    preliminary estimates.

    - [ho_bigmax_ge], [ho_bigmax_ge1], [ho_lambda_ge1],
      [ho_lambda_alpha], [ho_lambda_radius]: Lambda of thm:ho, l. 2807,
      dominates 1, rho and alpha_p for p <= q + 1;
    - [ho_closed_ball_convex]: closed balls are convex;
    - [ho_E_split]: E = |Df|_(oo,B(b,rho)) + rho^delta h_delta(Df|B(b,rho))
      is a real number with a real supremum S and a real Hölder
      constant hB;
    - [ho_lift_holder_closed]: MK2 (eq:ho:H-vs-E), l. 2858:
      h_delta(psi|B(b, rho)) <= K_psi with
      rho^delta K_psi <= 2 rho (1 + S) + rho^delta hB;
    - [ho_average_lower]: a lower bound on [0, 1] bounds the average
      from below;
    - [ho_q2_coefficient_bound]: MK2 l. 2905: A_nu(x) has the strong
      ellipticity bound c and norm at most M when the segment
      phi_nu([0, 1], x) lies in Z and D^2 G is in W(c, M) on Z (the
      convexity of W(c, M), l. 2867, in integral form);
    - [ho_scaled_norm_weight]: the scaled norm with weight t' is at
      most lambda times the scaled norm with weight t when
      t'^delta <= lambda t^delta, lambda >= 1. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  ProductInner InnerConvex GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner
  NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialConvexBound ContinuousMultilinearUP
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm
  CurrentMapDifferential RealPower RealPowerExponentOrder
  RealPowerDivision HolderConstant HolderConstantCalculus
  EllipticSystemForms EllipticLegendreSufficiency RegularityStatement
  DifferenceQuotientBasics SegmentAverage RegularityJetBounds
  RegularitySetup RegularityQ2Data RegularityQ2Bounds HoStatement
  HoLegendre HoScaledNormLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoBigmax.
Variable R : realType.

(** Source for [ho_bigmax_ge1]: MK2 thm:ho, l. 2807: the maximum
    max{1, alpha_0, ..., alpha_(n-1)} is at least 1. *)
Lemma ho_bigmax_ge1 (F : nat -> R) (n : nat) :
  1 <= \big[Num.max/1]_(j < n) F j.
Proof.
elim: n F=> [|n ih] F; first by rewrite big_ord0.
rewrite big_ord_recl le_max; apply/orP; right.
have -> : \big[Num.max/1]_(i < n) F (lift ord0 i) =
    \big[Num.max/1]_(i < n) F i.+1.
  by apply: eq_bigr=> i _; rewrite lift0.
exact: (ih (fun j => F j.+1)).
Qed.

(** Source for [ho_bigmax_ge]: MK2 thm:ho, l. 2807: alpha_p is at
    most max{1, alpha_0, ..., alpha_(n-1)} for p < n. *)
Lemma ho_bigmax_ge (F : nat -> R) (n p : nat) :
  (p < n)%N -> F p <= \big[Num.max/1]_(j < n) F j.
Proof.
elim: n F p=> [//|n ih] F p hp; rewrite big_ord_recl le_max.
have -> : \big[Num.max/1]_(i < n) F (lift ord0 i) =
    \big[Num.max/1]_(i < n) F i.+1.
  by apply: eq_bigr=> i _; rewrite lift0.
case: p hp=> [_|p hp]; first by rewrite lexx.
by rewrite (ih (fun j => F j.+1) p hp) orbT.
Qed.
End HoBigmax.

Section HoQ2Setup.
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
Local Notation second := (@regularity_second R m k).
Local Notation D := (@current_map_differential R m k).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation psi U f := (regularity_lift U f).

(** Source for [ho_lambda_ge1]: MK2 thm:ho, l. 2807: Lambda >= 1. *)
Lemma ho_lambda_ge1 (rho : R) (alpha : nat -> R) (q : nat) :
  1 <= ho_lambda rho alpha q.
Proof.
rewrite /ho_lambda -[X in X <= _]mul1r.
apply: ler_pM; [exact: ler01|exact: ler01| |exact: ho_bigmax_ge1].
by rewrite le_max lexx.
Qed.

(** Source for [ho_lambda_alpha]: MK2 thm:ho, l. 2807:
    alpha_p <= Lambda for p <= q + 1. *)
Lemma ho_lambda_alpha (rho : R) (alpha : nat -> R) (q p : nat) :
  (p <= q.+1)%N -> alpha p <= ho_lambda rho alpha q.
Proof.
move=> hp; have h1 := ho_bigmax_ge alpha (hp : (p < q.+2)%N).
apply: le_trans h1 _; rewrite /ho_lambda -[X in X <= _]mul1r.
apply: ler_wpM2r; first exact: le_trans ler01 (ho_bigmax_ge1 _ _).
by rewrite le_max lexx.
Qed.

(** Source for [ho_lambda_radius]: MK2 thm:ho, l. 2807: rho <= Lambda. *)
Lemma ho_lambda_radius (rho : R) (alpha : nat -> R) (q : nat) :
  rho <= ho_lambda rho alpha q.
Proof.
rewrite /ho_lambda.
have h1 : rho <= Num.max 1 rho by rewrite le_max lexx orbT.
have h0 : 0 <= Num.max 1 rho by rewrite le_max ler01.
apply: le_trans h1 _.
by have := ler_wpM2l h0 (ho_bigmax_ge1 alpha q.+2); rewrite mulr1.
Qed.

(** Source for [ho_closed_ball_convex]: closed balls in R^m are convex,
    Federer 2.8.1, p. 141, and 1.7.1, p. 32. *)
Lemma ho_closed_ball_convex (b : T) (r : R) :
  is_inner_convex (Bc b r : set X).
Proof.
move=> x y hx hy t ht0 ht1; move: hx hy.
rewrite /metric_closed_ball /= !inner_metric_distanceE=> hx hy.
have -> : b - ((1 - t) *: x + t *: y) = (1 - t) *: (b - x) + t *: (b - y).
  have hb : b = (1 - t) *: b + t *: b by rewrite -scalerDl subrK scale1r.
  by rewrite {1}hb !scalerBr opprD addrACA.
apply: le_trans (inner_norm_triangle hX _ _) _.
rewrite !inner_normZ !ger0_norm ?subr_ge0 //.
have ht1' : 0 <= 1 - t by rewrite subr_ge0.
have h1 := ler_wpM2l ht1' hx.
have h2 := ler_wpM2l ht0 hy.
by apply: le_trans (lerD h1 h2) _; rewrite -mulrDl subrK mul1r.
Qed.

(** Source for [ho_E_split]: MK2 thm:ho, l. 2805: if B(b, rho) lies in
    U and h_delta(Df|U) < oo, then E is the real number S + rho^delta hB,
    where S bounds |Df| on B(b, rho) and hB is a Hölder constant of Df
    on B(b, rho). *)
Lemma ho_E_split (U : set X) (f : X -> Y) (b : T) (rho delta : R) :
  0 <= rho -> 0 < delta -> Bc b rho `<=` U ->
  (holder_constant [set x : T | U x] (D U f : T -> TH) delta < +oo)%E ->
  exists S hB : R, 0 <= S /\ 0 <= hB /\
    (forall x, Bc b rho x -> NH (D U f x) <= S) /\
    is_holder_bound (Bc b rho) (D U f : T -> TH) delta hB /\
    ho_E U f b rho delta = (S + real_power rho delta * hB)%:E.
Proof.
move=> hrho hd hBU hfin.
have hsub : (Bc b rho : set T) `<=` [set x : T | U x] by move=> x /hBU.
have hfinB := le_lt_trans (holder_constant_subset _ _ hsub) hfin.
have [hHB hHBe] := holder_constant_finite_value hfinB.
set hB := fine _ in hHB hHBe.
have hB0 : 0 <= hB := hHB.1.
have hb : Bc b rho b by rewrite /metric_closed_ball /= mdistxx.
pose B0 := NH (D U f b) + hB * real_power rho delta.
have hbnd x : Bc b rho x -> NH (D U f x) <= B0.
  move=> hx.
  have -> : D U f x = D U f b + (D U f x - D U f b) by rewrite addrC subrK.
  apply: le_trans (inner_norm_triangle hH _ _) _; rewrite lerD2l.
  have := hHB.2 x b hx hb; rewrite inner_metric_distanceE=> h1.
  apply: le_trans h1 _; apply: ler_wpM2l=> //.
  apply: real_power_monotone=> //; first exact: mdist_ge0.
  by move: hx; rewrite /metric_closed_ball /= metric_sym.
have [S hS] : exists S : R,
    ereal_sup [set (NH (D U f x))%:E | x in Bc b rho] = S%:E.
  have hlo : ((NH (D U f b))%:E <=
      ereal_sup [set (NH (D U f x))%:E | x in Bc b rho])%E.
    by apply: ereal_sup_ubound; exists b.
  have hhi : (ereal_sup [set (NH (D U f x))%:E | x in Bc b rho] <=
      B0%:E)%E.
    by apply: ge_ereal_sup=> _ [x hx <-]; rewrite lee_fin; exact: hbnd.
  move: hlo hhi; case: (ereal_sup _)=> [S _ _| |]; first by exists S.
    by move=> _; rewrite leNgt ltry.
  by rewrite leNgt ltNyr.
have hSb x : Bc b rho x -> NH (D U f x) <= S.
  move=> hx; rewrite -lee_fin -hS; apply: ereal_sup_ubound; by exists x.
exists S, hB; split.
  by apply: le_trans (hSb b hb); exact: inner_norm_nonnegative.
split=> //; split=> //; split=> //.
by rewrite /ho_E /ho_scaled_norm hS hHBe -EFinM -EFinD.
Qed.

(** Source for [ho_power_interpolate]: for 0 <= a <= d, 0 < d and
    0 < delta <= 1, a <= d / d^delta * a^delta; used in MK2 thm:ho,
    (eq:ho:H-vs-E), l. 2858. *)
Lemma ho_power_interpolate (a d delta : R) :
  0 <= a -> a <= d -> 0 < d -> 0 < delta -> delta <= 1 ->
  a <= d / real_power d delta * real_power a delta.
Proof.
move=> ha had hd hd0 hd1.
have hq : 0 <= a / d by rewrite divr_ge0 // ltW.
have hq1 : a / d <= 1 by rewrite ler_pdivrMr // mul1r.
have h := real_power_exponent_order_below_one hq hq1 hd0 hd1.
rewrite real_power_one_exponent // real_power_division // in h.
have hPd : 0 < real_power d delta := real_power_strictly_positive delta hd.
rewrite ler_pdivrMr // in h.
have -> : d / real_power d delta * real_power a delta =
    real_power a delta / real_power d delta * d by ring.
exact: h.
Qed.

(** Source for [ho_lift_holder_closed]: MK2 thm:ho, (eq:ho:H-vs-E),
    l. 2858: if |Df| <= S and h_delta(Df|B(b, rho)) <= hB, then
    h_delta(psi|B(b, rho)) <= (1 + S) 2 rho / (2 rho)^delta + hB. *)
Lemma ho_lift_holder_closed (U : set X) (f : X -> Y) (b : T)
    (rho delta S hB : R) :
  norm_class GX GY U f 1%N -> Bc b rho `<=` U -> 0 < rho ->
  0 < delta -> delta <= 1 -> 0 <= S ->
  (forall x, Bc b rho x -> NH (D U f x) <= S) ->
  is_holder_bound (Bc b rho) (D U f : T -> TH) delta hB ->
  is_holder_bound (Bc b rho) (psi U f : T -> TP) delta
    ((1 + S) * (2 * rho / real_power (2 * rho) delta) + hB).
Proof.
move=> hf hBU hrho hd hd1 hS0 hS [hB0 hH].
have h2r : 0 < 2 * rho by rewrite mulr_gt0.
have hc0 : 0 <= 2 * rho / real_power (2 * rho) delta.
  by rewrite divr_ge0 ?real_power_nonnegative // ltW.
split; first by rewrite addr_ge0 // mulr_ge0 // addr_ge0.
move=> x y hx hy.
rewrite real_norm_metric_distanceE inner_metric_distanceE.
set a := NX (x - y).
have ha : 0 <= a := inner_norm_nonnegative hX _.
have had : a <= 2 * rho.
  rewrite /a; have -> : x - y = (x - b) + (b - y) by rewrite addrA subrK.
  apply: le_trans (inner_norm_triangle hX _ _) _.
  rewrite -[x - b]opprB inner_normN.
  move: hx hy; rewrite /metric_closed_ball /= !inner_metric_distanceE.
  by move=> hx hy; rewrite mulr2n mulrDl mul1r; exact: lerD.
have hF := current_map_differential_class_one_field hf.
have hfL : NY (f x - f y) <= S * a.
  have hcb := (@norm_differential_convex_bound R X Y NX NY GX GY U
    (Bc b rho : set X) f S (ho_closed_ball_convex (b := b) (r := rho)) hS0).
  apply: (hcb _ x y hx hy).
  move=> z hz; exists (D U f z); split.
    exact: norm_class_one_differential hF _ (hBU z hz).
  move=> v; apply: le_trans (hilbert_hom_apply_bound _ _) _.
  by apply: ler_wpM2r; [exact: inner_norm_nonnegative|exact: hS].
have hDf : NH (D U f x - D U f y) <= hB * real_power a delta.
  by have := hH x y hx hy; rewrite !inner_metric_distanceE.
have hint := ho_power_interpolate ha had h2r hd hd1.
rewrite regularity_pair_sub /=.
apply: le_trans (regularity_product_norm_le _) _ => /=.
rewrite mulrDl; apply: lerD; last exact: hDf.
have -> : (1 + S) * (2 * rho / real_power (2 * rho) delta) *
    real_power a delta = (1 + S) * (2 * rho / real_power (2 * rho) delta *
    real_power a delta) by rewrite !mulrA.
rewrite mulrDl mul1r; apply: lerD; first exact: hint.
by apply: le_trans hfL _; apply: ler_wpM2l.
Qed.

(** Source for [ho_lift_holder_scale]: MK2 thm:ho, (eq:ho:H-vs-E),
    l. 2858: rho^delta ((1 + S) 2 rho / (2 rho)^delta + hB) <=
    2 rho (1 + S) + rho^delta hB. *)
Lemma ho_lift_holder_scale (rho delta S hB : R) :
  0 < rho -> 0 < delta -> 0 <= S ->
  real_power rho delta *
    ((1 + S) * (2 * rho / real_power (2 * rho) delta) + hB) <=
  2 * rho * (1 + S) + real_power rho delta * hB.
Proof.
move=> hrho hd hS0.
have h2r : 0 < 2 * rho by rewrite mulr_gt0.
have hP2 : 0 < real_power (2 * rho) delta := real_power_strictly_positive _ h2r.
have hPle : real_power rho delta <= real_power (2 * rho) delta.
  by apply: real_power_monotone=> //; [exact: ltW|rewrite ler_peMl // ?ltW;
    lra].
rewrite mulrDr lerD2r.
have -> : real_power rho delta *
    ((1 + S) * (2 * rho / real_power (2 * rho) delta)) =
    (1 + S) * (2 * rho) * (real_power rho delta /
      real_power (2 * rho) delta) by rewrite !mulrA; ring.
rewrite [X in _ <= X]mulrC -[X in _ <= X]mulr1; apply: ler_wpM2l.
  by rewrite mulr_ge0 ?addr_ge0 // ltW.
by rewrite ler_pdivrMr // mul1r.
Qed.

(** Source for [ho_average_lower]: Federer 5.2.15, p. 555, the
    averages over [0, 1]: a <= g <= b on [0, 1] gives a <= avg g. *)
Lemma ho_average_lower (g : R -> R) (a b : R) :
  segment_regular g -> (forall t, 0 <= t <= 1 -> a <= g t <= b) ->
  a <= segment_average g.
Proof.
move=> hg hab.
have := @segment_average_dist R g (fun _ => (a + b) / 2) ((b - a) / 2) hg
  (segment_regular_const _).
rewrite segment_average_const ler_norml=> h.
have /andP [h1 _] : - ((b - a) / 2) <= segment_average g - (a + b) / 2 <=
    (b - a) / 2.
  apply: h=> t ht; have /andP [ha hb] := hab t ht.
  by rewrite ler_norml; apply/andP; split; lra.
lra.
Qed.

(** Source for [ho_q2_coefficient_bound]: MK2 thm:ho, l. 2905: if
    the segment phi_nu([0, 1], x) lies in Z and the maps Upsilon of
    (vii) take values in W(c, M) on Z, then A_nu(x) has the strong
    ellipticity bound c and norm at most M. *)
Lemma ho_q2_coefficient_bound (V : set P) (G : P -> R^o) (U : set X)
    (f : X -> Y) (i : 'I_m) (t : R) (x : X) (Z : set P) (c M : R) :
  norm_class GP GS V G 2 -> Z `<=` V -> 0 < c -> 0 <= M ->
  (forall s, 0 <= s <= 1 -> Z (regularity_segment U f i t x s)) ->
  (forall w : P, Z w -> exists Ups : S_m H R^o 2,
    ho_legendre_set c M Ups /\ forall sigma tau : H,
      Ups [tuple sigma; tau] = second V G ((0, 0), sigma) ((0, 0), tau) w) ->
  is_strong_ellipticity_bound (regularity_q2_coefficient V G U f i t x) c /\
  (symmetric_operator_norm GH.1 NR (regularity_q2_coefficient V G U f i t x)
    <= M%:E)%E.
Proof.
move=> hG hZV hc hM hseg hUps.
have hsegV s : 0 <= s <= 1 -> V (regularity_segment U f i t x s).
  by move=> hs; apply: hZV; exact: hseg.
have hE s u : regularity_q2_coefficient V G U f i t x [tuple s; u] =
    segment_average (fun r =>
      second V G ((0, 0), s) ((0, 0), u) (regularity_segment U f i t x r)).
  by rewrite regularity_q2_coefficientE.
have hreg w1 w2 : segment_regular (fun r =>
    second V G w1 w2 (regularity_segment U f i t x r)).
  exact: (regularity_second_segment_regular w1 w2 hG hsegV).
have hpt r : 0 <= r <= 1 -> forall s u : H,
    `|second V G ((0, 0), s) ((0, 0), u) (regularity_segment U f i t x r)|
      <= M * NH s * NH u /\
    forall v y, c * NX v ^+ 2 * NY y ^+ 2 <=
      second V G ((0, 0), r1 v y) ((0, 0), r1 v y)
        (regularity_segment U f i t x r).
  move=> hr s u.
  have [Ups [hW hUe]] := hUps _ (hseg r hr).
  have [hell hnorm] := ho_legendre_set_bound hc hW.
  split; first by rewrite -hUe; exact: elliptic_form_value_bound hnorm s u.
  move=> v y; rewrite -hUe.
  exact: ((elliptic_legendre_hadamard_equivalence _ _).1 hell).2 v y.
split.
  apply/elliptic_legendre_hadamard_equivalence; split=> // v y.
  rewrite /elliptic_form_value hE.
  apply: (ho_average_lower (b := M * NH (r1 v y) * NH (r1 v y)))=> //.
  move=> r hr; have [h1 h2] := hpt r hr (r1 v y) (r1 v y).
  by rewrite h2 /=; move: h1; rewrite ler_norml=> /andP [_ ->].
have hd := @regularity_form_distance R m k (regularity_q2_coefficient V G U f i
  t x) 0 M hM.
rewrite subr0 in hd; apply: hd=> s u.
rewrite (_ : (0 : S_m H R^o 2) [tuple s; u] = 0) // sub0r normrN hE.
apply: segment_average_bound=> // r hr.
exact: (hpt r hr s u).1.
Qed.
End HoQ2Setup.

Section HoScaledNormWeight.
Variables (R : realType) (T W : metricType R) (N : W -> R).

(** Source for [ho_scaled_norm_weight]: MK2 thm:ho, (eq:ho:F2),
    l. 2949: the scaled norm with weight t' is at most lambda times the
    scaled norm with weight t when t'^delta <= lambda t^delta and
    lambda >= 1. *)
Lemma ho_scaled_norm_weight (v : T -> W) (K : set T) (t t' delta lam : R)
    (x0 : T) :
  (forall w, 0 <= N w) -> K x0 -> 1 <= lam ->
  real_power t' delta <= lam * real_power t delta ->
  (ho_scaled_norm N v K t' delta <=
    lam%:E * ho_scaled_norm N v K t delta)%E.
Proof.
move=> hN hx0 hlam hP.
have hlam0 : 0 <= lam := le_trans ler01 hlam.
have hh0 := holder_constant_nonnegative K v delta.
have hs0 : (0 <= ereal_sup [set (N (v x))%:E | x in K])%E.
  apply: le_trans (_ : (N (v x0))%:E <= _)%E; first by rewrite lee_fin.
  by apply: ereal_sup_ubound; exists x0.
rewrite /ho_scaled_norm ge0_muleDr //; last first.
  by apply: mule_ge0=> //; rewrite lee_fin; exact: real_power_nonnegative.
apply: leeD.
  move: hs0; case: (ereal_sup _)=> [s| |] //.
    rewrite -EFinM !lee_fin=> hs.
    by rewrite -[X in X <= _]mul1r; apply: ler_wpM2r.
  by rewrite gt0_muley ?lte_fin // (lt_le_trans ltr01 hlam).
by rewrite muleA -EFinM; apply: lee_wpmul2r=> //; rewrite lee_fin.
Qed.
End HoScaledNormWeight.
