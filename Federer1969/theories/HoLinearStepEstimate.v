(** MK2.tex, proof of lem:ho:tower, ll. 2575–2640 (Federer (1969),
    5.2.15, p. 558, with the estimate of lem:H, ll. 2358–2478): the
    quantitative difference-quotient step for a linear system.

    - [ho_linear_limit_closure]: if v_n -> v uniformly on K and the
      scaled norms of the v_n on K are at most C, then so is the scaled
      norm of v (K nonempty, weight t > 0).
    - [ho_linear_step_estimate]: with the number Gamma of lem:H
      ([ho_interior_estimate]), for a solution g on U(b, rho) of the
      system with coefficient A and source Omega, with D_i A, D_i Omega
      and D g bounded by a1, o1, g0 and Hölder with constants a2, o2,
      g1, and with the hypotheses of lem:H on B(b, r'), r < r'' < r' <
      rho, the partial derivative D_i g is of class 1 on U(b, r'') and
        |D D_i g|_(oo,B(b,r)) + tau^delta h_delta(D D_i g | B(b, r))
          <= Gamma (tau^(-1) g0 + (o1 + a1 g0)
                    + tau^delta (o2 + a2 g0 + a1 g1)),  tau = r' - r.
      The difference quotients g_n with steps (rho - r')/(n + 2) solve
      the systems of RegularityLinearQuotient.v on U(b, r'); lem:H
      (eq:H:concl) bounds their scaled norms uniformly (MK2
      eq:tower:uniform), with the bounds eq:tower:nu-bounds of
      RegularityLinearBounds.v; the differentials of the g_n converge
      uniformly on B(b, r) by [regularity_linear_local_step], and the
      bound passes to the limit by [ho_linear_limit_closure]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts NormDifferentialUP NormClassOneUP NormRegularity
  CoveringFamilyUP MetricClosedBalls SymmetricForms SymmetricOperatorNorm
  CurrentMapDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower HolderConstant HolderConstantCalculus
  ExtendedSupremumUP EllipticInwardBalls EllipticSystemForms
  EllipticTestGradient FrozenSystemStatements EllipticDistributionLimitUP
  SubmanifoldCompactChartExistence RegularityStatement
  DifferenceQuotientBasics RegularityEquationRestrict RegularityHolderStep
  CoordinateProjection RegularityLinearQuotient RegularityLinearBounds
  RegularityLinearLocal HoStatement HoScaledNormLaws HoInteriorBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoLinearLimitClosure.
Variables (R : realType) (T : metricType R).
Variables (W : lmodType R) (B : W -> W -> R).
Hypothesis hB : is_inner_product B.
Local Notation N := (inner_norm hB).
Local Notation MW := (inner_metric_space hB).

(** Source for [ho_holder_quotient_le]: Federer 5.2.1, p. 532: each
    distance quotient is at most h_delta; for x = y it is zero. *)
Lemma ho_holder_quotient_le (K : set T) (f : T -> MW) (delta : R) x y :
  K x -> K y ->
  ((mdist (f x) (f y) / real_power (mdist x y) delta)%:E <=
    holder_constant K f delta)%E.
Proof.
move=> hx hy; have [->|hxy] := eqVneq x y.
  by rewrite mdistxx mul0r; exact: holder_constant_nonnegative.
apply: (extended_supremum_upper (holder_constant_specification K f delta)).
by right; exists x, y.
Qed.

(** Source for [ho_linear_limit_closure]: MK2 lem:ho:tower, proof,
    l. 2627 (with 5.2.2, p. 533): a uniform bound C of the scaled norms
    of v_n on K passes to a uniform limit v. *)
Lemma ho_linear_limit_closure (K : set T) (vn : nat -> T -> MW)
    (v : T -> MW) (t delta C : R) (x0 : T) :
  K x0 -> 0 < t ->
  (forall e : R, 0 < e ->
    eventually [set n | forall x, K x -> mdist (v x) (vn n x) < e]) ->
  (forall n, (@ho_scaled_norm R T MW N (vn n) K t delta <= C%:E)%E) ->
  (@ho_scaled_norm R T MW N v K t delta <= C%:E)%E.
Proof.
move=> hx0 ht hconv hb.
set p := real_power t delta.
have hp : 0 < p.
  rewrite /p real_power_positive_base //.
  exact: real_exponential_positive (@RealExponential.laws R) _.
pose q (f : T -> MW) x y := mdist (f x) (f y) / real_power (mdist x y) delta.
have hq0 f x y : 0 <= q f x y.
  by apply: divr_ge0; [exact: mdist_ge0|exact: real_power_nonnegative].
(* The inequality for each v_n. *)
have hn n z x y : K z -> K x -> K y -> N (vn n z) + p * q (vn n) x y <= C.
  move=> hz hx hy; rewrite -lee_fin; apply: le_trans (hb n).
  rewrite /ho_scaled_norm EFinD EFinM; apply: leeD.
    by apply: ereal_sup_ubound; exists z.
  apply: lee_wpmul2l; first by rewrite lee_fin ltW.
  exact: ho_holder_quotient_le.
(* The inequality for the limit. *)
have hv z x y : K z -> K x -> K y -> N (v z) + p * q v x y <= C.
  move=> hz hx hy; apply/ler_addgt0Pr=> e he.
  set dd := real_power (mdist x y) delta.
  have hdd : 0 <= dd^-1 by rewrite invr_ge0; exact: real_power_nonnegative.
  set kk := p * dd^-1.
  have hkk : 0 <= kk by apply: mulr_ge0=> //; exact: ltW.
  have hk1 : 0 < 1 + 2 * kk by apply: ltr_wpDr=> //; exact: mulr_ge0.
  set e' := e / (1 + 2 * kk).
  have he' : 0 < e' by apply: divr_gt0.
  have [n hnn] := filter_ex (hconv e' he').
  have hz' := hnn z hz; have hx' := hnn x hx; have hy' := hnn y hy.
  rewrite !inner_metric_distanceE in hz' hx' hy'.
  have hqv : p * q v x y = kk * N (v x - v y).
    by rewrite /q inner_metric_distanceE /kk /dd mulrA mulrAC.
  have hqn : p * q (vn n) x y = kk * N (vn n x - vn n y).
    by rewrite /q inner_metric_distanceE /kk /dd mulrA mulrAC.
  have hN := hn n z x y hz hx hy; rewrite hqn in hN; rewrite hqv.
  have h1 : N (v z) <= N (vn n z) + e'.
    have hE : v z = vn n z + (v z - vn n z) by rewrite addrC subrK.
    rewrite [X in N X]hE; apply: le_trans (inner_norm_triangle hB _ _) _.
    by apply: lerD=> //; exact: ltW.
  have h2 : N (v x - v y) <= N (vn n x - vn n y) + 2 * e'.
    have hE : v x - v y =
        (v x - vn n x) + ((vn n x - vn n y) + (vn n y - v y)).
      by rewrite addrA subrKA subrKA.
    rewrite [X in N X]hE; apply: le_trans (inner_norm_triangle hB _ _) _.
    apply: le_trans (lerD (lexx _) (inner_norm_triangle hB _ _)) _.
    rewrite -[vn n y - v y]opprB inner_normN.
    have hx'' := ltW hx'; have hy'' := ltW hy'; lra.
  have he'E : e' * (1 + 2 * kk) = e.
    by rewrite /e' mulrC mulrCA divff ?mulr1 // gt_eqF.
  apply: le_trans (lerD h1 (ler_wpM2l hkk h2)) _.
  rewrite -he'E; move: hN; set a := N (vn n z); set c := N (vn n x - _).
  by move=> hN; rewrite mulrDr mulrDl mul1r; lra.
(* The supremum part is a real number s. *)
have hS z : K z -> ((N (v z))%:E <=
    ereal_sup [set (N (v x))%:E | x in K])%E.
  by move=> hz; apply: ereal_sup_ubound; exists z.
have hSC : (ereal_sup [set (N (v x))%:E | x in K] <= C%:E)%E.
  apply: ge_ereal_sup=> _ [z hz <-]; rewrite lee_fin.
  have := hv z z z hz hz hz; rewrite /q mdistxx mul0r mulr0 addr0.
  by [].
have [s [hSs hsC]] : exists s : R,
    ereal_sup [set (N (v x))%:E | x in K] = s%:E /\ s <= C.
  move: (hS x0 hx0) hSC; case: (ereal_sup _)=> [s| |] //=.
  by move=> _ hs; exists s; split=> //; rewrite -lee_fin.
have hzs z : K z -> N (v z) <= s by move=> hz; rewrite -lee_fin -hSs; exact: hS.
(* The Hölder bound (C - s) / p. *)
have hpq x y : K x -> K y -> p * q v x y <= C - s.
  move=> hx hy.
  suff hs : s <= C - p * q v x y by lra.
  rewrite -lee_fin -hSs; apply: ge_ereal_sup.
  move=> _ [z hz <-]; rewrite lee_fin lerBrDr; exact: hv.
have hbeta : 0 <= (C - s) / p by rewrite divr_ge0 ?subr_ge0 // ltW.
have hH : is_holder_bound K v delta ((C - s) / p).
  split=> // x y hx hy; have [->|hxy] := eqVneq x y.
    rewrite !mdistxx; apply: mulr_ge0=> //; exact: real_power_nonnegative.
  have hd : 0 < real_power (mdist x y) delta.
    by apply: real_power_strictly_positive; rewrite mdist_gt0.
  have := hpq x y hx hy; rewrite /q mulrC -ler_pdivlMr // => h.
  by rewrite -ler_pdivrMr // mulrC.
apply: le_trans (ho_scaled_norm_bound t hzs (holder_constant_least_finite hH))
  _.
by rewrite lee_fin mulrC divfK ?gt_eqF // addrC subrK.
Qed.
End HoLinearLimitClosure.

Section HoLinearStepEstimate.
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

(** Source for [ho_linear_step_estimate]: MK2 lem:ho:tower, proof,
    ll. 2575–2640 (eq:tower:nu-pde, eq:tower:nu-bounds,
    eq:tower:uniform and the limit), with lem:H, (eq:H:concl), l. 2393,
    and Federer 5.2.15, p. 558: the quantitative difference-quotient
    step for a linear system. Gamma is the number of lem:H. *)
Theorem ho_linear_step_estimate (c M delta eps0 Gamma0 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c <= M -> 0 < delta -> delta <= 1 ->
  exists Gamma : R, 0 < Gamma /\
  forall (A dA : X -> S_m H R^o 2) (Om dOm : X -> H) (g : X -> Y)
      (i : 'I_m) (b : T) (r r2 r' rho h a1 a2 o1 o2 g0 g1 : R),
    0 < r -> r < r2 -> r2 < r' -> r' < rho ->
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
    (forall x, Bc b r' x -> is_strong_ellipticity_bound (A x) c /\
      (symmetric_operator_norm GH.1 NS (A x) <= M%:E)%E) ->
    elliptic_coefficient_holder_bound (Bc b r') A delta h ->
    real_power r' delta * h <= Num.min eps0 (c / 4) ->
    regularity_weak_equation (Bo b rho) A Om g ->
    norm_class GX GY (Bo b r2) (fun x => D (Bo b rho) g x (e i)) 1%N /\
    (@ho_scaled_norm R T TH NH
      (D (Bo b r2) (fun x => D (Bo b rho) g x (e i)) : T -> TH)
      (Bc b r) (r' - r) delta <=
      (Gamma * ((r' - r)^-1 * g0 + (o1 + a1 * g0) +
        real_power (r' - r) delta * (o2 + (a2 * g0 + a1 * g1))))%:E)%E.
Proof.
move=> h5214 hc hcM hd0 hd1.
have [Gamma [hG hEst]] := ho_interior_estimate h5214 hc hcM hd0.
exists Gamma; split=> // A dA Om dOm g i b r r2 r' rho h a1 a2 o1 o2 g0 g1
  hr hrr2 hr2r' hr'rho hAd ha1 hdA1 hdA2 hOd ho1 hdO1 hdO2 hg hg0 hgb hg1
  hAell hAh hsmall hEq.
have hrr' : r < r' := lt_trans hrr2 hr2r'.
have hbb : Bc b r' b.
  by rewrite /metric_closed_ball /= mdistxx; exact: ltW (lt_trans hr hrr').
have [hAb hAM] := hAell b hbb.
have [hh0 _] := hAh.
have hc4 : c / 4 <= c / 2.
  by rewrite ler_pdivrMr // mulrAC ler_pdivlMr // ler_pM2l //; lra.
have hsc : real_power r' delta * h <= c / 2.
  by apply: le_trans hsmall _; rewrite ge_min hc4 orbT.
have heps : real_power r' delta * h <= eps0.
  by apply: le_trans hsmall _; rewrite ge_min lexx.
(* The qualitative step and the convergence of the differentials. *)
pose R0 := (r2 + r') / 2.
have hr2R0 : r2 < R0 by rewrite /R0; lra.
have hR0r' : R0 < r' by rewrite /R0; lra.
have hr2 : 0 < r2 := lt_trans hr hrr2.
have [hw1 [_ hconv]] := @regularity_linear_local_step R m k c M delta eps0
  Gamma0 A dA Om dOm g i b r2 R0 r' rho h a1 a2 o1 o2 g0 g1 h5214 hr2 hr2R0
  hR0r' hr'rho hc hcM hd0 hd1 hAd ha1 hdA1 hdA2 hOd ho1 hdO1 hdO2 hg hg0 hgb
  hg1 hAb hAM hAh hsc heps hEq.
split=> //.
(* The data of the difference quotients. *)
pose d := rho - r'.
have hd : 0 < d by rewrite /d subr_gt0.
have hR1 : rho - d = r' by rewrite /d opprB addrC subrK.
pose tn n := d / (n%:R + 2).
have hstep n : 0 < tn n /\ tn n < d := regularity_linear_step_size n hd.
have hInt (s : R) y : Bo b s y -> norm_domain_interior NX (Bo b s) y.
  exact: elliptic_euclidean_ball_interior.
have hseg t x : 0 < t -> t < d -> Bc b r' x ->
    forall s, 0 <= s <= 1 -> Bo b rho (x + s *: (t *: e i)).
  move=> ht htd hx s /andP [hs0 hs1]; rewrite scalerA.
  apply: (metric_open_ball_coordinate_shift (d := t)).
  - exact: mulr_ge0 hs0 (ltW ht).
  - by rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r=> //; exact: ltW ht.
  - change (is_true (mdist b x < rho - t)).
    apply: le_lt_trans hx _; rewrite ltrBrDl; move: htd; rewrite /d; lra.
have hsub x : Bo b r' x -> Bc b r' x.
  by rewrite /metric_closed_ball /metric_open_ball /= => hx; exact: ltW.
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
pose gn n := difference_quotient g i (tn n).
have hSb n x : Bc b r' x -> NH (S n x) <= sigma0.
  move=> hx; have [ht htd] := hstep n.
  have hsx := hseg _ _ ht htd hx.
  apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normN; apply: lerD.
    exact: (regularity_linear_zeta_bound hOd ho1 hdO1 ht hsx).
  exact: (regularity_linear_eta_bound hAd ha1 hdA1 hg0 hgb ht hsx).
have hSh n : is_holder_bound (Bc b r') (S n : T -> TH) delta sigma1.
  split=> // x y hx hy; have [ht htd] := hstep n.
  have hsx := hseg _ _ ht htd hx; have hsy := hseg _ _ ht htd hy.
  rewrite !inner_metric_distanceE /S regularity_linear_regroup.
  apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normN mulrDl; apply: lerD.
    exact: (regularity_linear_zeta_holder hOd hdO2 ht hsx hsy).
  exact: (regularity_linear_eta_holder hAd ha1 hdA1 hdA2 hg0 hgb hg1 ht hsx
    hsy).
have hgc n : norm_class GX GY (Bo b r') (gn n) 1%N.
  have [ht htd] := hstep n.
  by have := difference_quotient_class_one i ht (ltW htd) hg; rewrite hR1.
have hgh n : (holder_constant (Bo b r')
    (D (Bo b r') (gn n) : T -> TH) delta < +oo)%E.
  have [ht htd] := hstep n.
  have hB := difference_quotient_holder_bound i ht (ltW htd) hg hg1
    (S := Bo b (rho - d)) (fun x hx => hx).
  rewrite hR1 in hB.
  exact: le_lt_trans (holder_constant_least_finite hB) (ltry _).
have hgb' n x : Bo b r' x -> NY (gn n x) <= g0.
  move=> hx; have [ht htd] := hstep n.
  have hsx := hseg _ _ ht htd (hsub x hx).
  exact: (regularity_linear_quotient_bound hg hg0 hgb ht hsx).
have hSc n : norm_class_zero NX NH (Bo b r') (S n).
  apply: holder_constant_class_zero (@hInt r') hd0 _.
  apply: le_lt_trans (holder_constant_least_finite (c := sigma1) _) (ltry _).
  have [_ hh] := hSh n.
  by split=> // x y hx hy; exact: hh x y (hsub x hx) (hsub y hy).
have hAc tau sigma : norm_class_zero NX NS (Bo b rho)
    (fun y => (efv (A y) tau sigma : R^o)).
  by have [L [hL _]] := hAd tau sigma; exact: norm_class_one_zero hL.
have hOc : norm_class_zero NX NH (Bo b rho) Om.
  by have [L [hL _]] := hOd; exact: norm_class_one_zero hL.
have hEqn n : regularity_weak_equation (Bo b r') A (S n) (gn n).
  have [ht htd] := hstep n.
  have hE := regularity_linear_difference_quotient_equation i hAc hOc hg hEq
    ht htd.
  by rewrite hR1 in hE.
(* The uniform bound of lem:H, eq:tower:uniform. *)
set tau := r' - r.
have htau : 0 < tau by rewrite /tau subr_gt0.
set C := Gamma * (tau^-1 * g0 + (o1 + a1 * g0) +
  real_power tau delta * (o2 + (a2 * g0 + a1 * g1))).
have hbound n : (@ho_scaled_norm R T TH NH (D (Bo b r') (gn n) : T -> TH)
    (Bc b r) tau delta <= C%:E)%E.
  have [_ hE] := hEst A (S n) (gn n) b r r' h hr hrr' hAell hAh hsmall
    (hgc n) (hgh n) (hSc n) (hEqn n).
  apply: le_trans hE _.
  have hsup : (ereal_sup [set (NY (gn n x))%:E | x in Bo b r'] <= g0%:E)%E.
    by apply: ge_ereal_sup=> _ [x hx <-]; rewrite lee_fin; exact: hgb' n x hx.
  have hSS : (@ho_scaled_norm R T TH NH (S n : T -> TH) (Bc b r') tau delta
      <= (sigma0 + real_power tau delta * sigma1)%:E)%E.
    exact: ho_scaled_norm_bound (hSb n) (holder_constant_least_finite (hSh n)).
  rewrite /C EFinM -addrA EFinD EFinM; apply: lee_wpmul2l.
    by rewrite lee_fin; exact: ltW.
  apply: leeD=> //; apply: lee_wpmul2l=> //.
  by rewrite lee_fin invr_ge0; exact: ltW.
(* The limit, by the closure lemma. *)
have hK : compact (Bc b r) := @euclidean_inner_closed_ball_compact R m b r.
have hKU : Bc b r `<=` Bo b r2.
  by move=> x; rewrite /metric_closed_ball /metric_open_ball /= => hx;
    exact: le_lt_trans hx hrr2.
have hb0 : Bc b r b.
  by rewrite /metric_closed_ball /= mdistxx; exact: ltW.
apply: (@ho_linear_limit_closure R T H _ hH (Bc b r)
  (fun n => (D (Bo b r') (gn n) : T -> TH)) _ tau delta C b hb0 htau)
  => [e0 he0|n]; last exact: hbound n.
apply: filterS (hconv _ hK hKU e0 he0)=> n hn x hx.
have hx2 := hKU x hx.
have hsub2 : Bo b r2 `<=` Bo b r'.
  by move=> y; rewrite /metric_open_ball /= => hy; exact: lt_trans hy hr2r'.
rewrite -(current_map_differential_open_subset (hgc n) hsub2 (hInt r2 x hx2)).
exact: hn x hx.
Qed.
End HoLinearStepEstimate.
