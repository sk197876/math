(** MK2, Lemma 6.27(g), p. 27. The nested-ball recurrence applied to
    the actual differentiated gradients and fluxes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts ScalarInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityOmegaHolder RegularityEquationAll RegularityEquationRestrict RegularityLinearBallData
  SubmanifoldCompactChartExistence
  SymmetricForms SymmetricOperatorNorm ExteriorIndices Shuffles
  EllipticSystemForms FrozenSystemStatements CoveringFamilyUP MetricClosedBalls
  RealPower HolderConstant HoStatement HoScaledNormLaws.
From MK2 Require Import LegendreSet FluxRecursion CoordinateLeibniz
  FluxProductBound LinearTowerInterior LinearTowerSum TowerRadii TowerWordMax.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearTowerBalls.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation F := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (@scalar_inner_productP R).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (inner_norm_real_norm hS).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation B := (@metric_closed_ball R T).
Local Notation V := (@metric_open_ball R T).
Local Notation opnorm A :=
  (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2 A).

Local Notation grad U f s :=
  (@current_map_differential R m k U (regularity_partial hY U f s)).
Local Notation source U Om s := (regularity_partial hH U Om s).
Local Notation flux U A f Om s := (@mk2_6_20_flux R m k U A f Om s).
Local Notation scaled := (@ho_scaled_norm R T TH NH).

(** [a0] and [a1] bound the sizes and Hölder constants of the
    coefficient derivatives. [O] bounds the load derivatives with
    the gap as their weight. [a] bounds the weighted coefficients.
    The conclusion keeps the precise scalar sum of equation (5). *)
Theorem mk2_6_27_tower_on_balls (c M delta : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps Gamma, 0 < eps /\ 0 < Gamma /\
  forall (U : set X) (A : X -> S_m H R^o 2) (f : X -> Y) (Om : X -> H)
      (hU : forall x, U x -> norm_domain_interior NX U x),
  forall q (b : T) (K0 : set T) r rho h (dA : seq 'I_m -> X -> F) a0 a1 O a,
    0 < r -> r < rho -> V b rho `<=` U -> V b rho `<=` K0 ->
    (forall x, K0 x -> mk2_6_19_W c M (A x)) ->
    elliptic_coefficient_holder_bound K0 A delta h ->
    real_power rho delta * h <= eps ->
    is_holder_jet_class hY U f q delta ->
    (forall u v : H, norm_class GX GS U
      (fun z => (A z [tuple u; v] : R^o)) q.-1) ->
    norm_class GX GH U Om q.-1 ->
    regularity_weak_equation U A Om f ->
    (forall w x (u v : H), (size w < q)%N -> U x ->
      elliptic_form_value (dA w x) u v =
        regularity_partial hS U (fun z => (A z [tuple u; v] : R^o)) w x) ->
    (forall j, 0 <= a0 j) -> (forall j, 0 <= a1 j) ->
    (forall j, 0 <= O j) -> 0 <= a ->
    (forall w x, (size w < q)%N -> K0 x ->
      (opnorm (dA w x) <= (a0 (size w))%:E)%E) ->
    (forall w x y, (size w < q)%N -> K0 x -> K0 y ->
      (opnorm (dA w x - dA w y)%R <=
       (a1 (size w) * real_power (mdist x y) delta)%:E)%E) ->
    let tau := (rho-r) / q.+1%:R in
    let radius p := rho - p.+1%:R * tau in
    (forall w, (size w < q)%N ->
      (scaled (source U Om w) K0 tau delta <= (O (size w))%:E)%E) ->
    (forall j, (0 < j < q)%N ->
      tau ^+ j * (a0 j + real_power tau delta * a1 j) <= a) ->
    exists N : nat -> R,
      (forall p, 0 <= N p) /\
      (forall w, (size w < q)%N ->
        (scaled (grad U f w) (B b (radius (size w))) tau delta <= (N (size w).+1)%:E)%E) /\
      (forall G : R, 0 <= G -> (scaled (grad U f [::]) K0 rho delta <= G%:E)%E ->
        (0 < q)%N -> N 1%N <= G) /\
      (\sum_(p < q) tau ^+ (val p) * N (val p).+1 <=
        (1 + Gamma * (1 + 2 ^+ q * a)) ^+ q *
          (N 1%N + \sum_(j < q) tau ^+ (val j) * O j)).
Proof.
move=> hm hc hcM hd hd1.
have [eps [Gamma [heps [hGamma hInterior]]]] :=
  @mk2_6_27_coordinate_interior_step R m k c M delta hm hc hcM hd hd1.
exists eps, Gamma; split=> //; split=> //.
move=> U A f Om hU q b K0 r rho h dA a0 a1 O a hr hrr hBU hBK hW hHolder hSmall hf hA hO hEq
  hDA ha0 ha1 hO0 ha hAnorm hAholder tau radius hOm hCoeff.
have [ht [htr [hrq [hradius [hgap hRatio]]]]] :=
  @mk2_6_27_tower_gap_laws R rho r q hr hrr.
have hRadius p : (p <= q)%N -> r <= radius p /\ radius p < rho.
  by move=> hp; exact: (andP (hradius p hp)).
have hRadiusMono j p : (j <= p)%N -> radius p <= radius j.
  move=> hjp; rewrite /radius lerD2l lerN2.
  have hj : (j.+1%:R : R) <= p.+1%:R by rewrite ler_nat ltnS.
  exact: (@ler_wpM2r R tau (ltW ht) _ _ hj).
have hBallOpen p : (p <= q)%N -> B b (radius p) `<=` V b rho.
  move=> hp x hx; exact: le_lt_trans hx (hRadius p hp).2.
have hBall p : (p <= q)%N -> B b (radius p) `<=` K0.
  by move=> hp x hx; apply: hBK; exact: (hBallOpen p hp x hx).
have hBallU p : (p <= q)%N -> B b (radius p) `<=` U.
  by move=> hp x hx; apply: hBU; exact: (hBallOpen p hp x hx).
have hCenter p : (p <= q)%N -> B b (radius p) b.
  move=> hp; rewrite /metric_closed_ball /= mdistxx.
  exact: le_trans (ltW hr) (hRadius p hp).1.
have hJet w : (size w < q)%N -> is_holder_jet_class hH U (grad U f w) 0 delta.
  move=> hw.
  have hPart := @regularity_holder_class_partial_seq R m Y _ hY U f w q delta hU hd (ltnW hw) hf.
  have hOne : (1 <= q - size w)%N by rewrite subn_gt0.
  have hPartOne := @regularity_holder_class_lower_le R m Y _ hY U _ _ _ delta
    hU hd (ltW hd1) hOne hPart.
  exact: (@regularity_holder_class_differential R m k U _ 0%N delta hU hd (ltW hd1) hPartOne).
have hGradH w p : (size w < q)%N -> (p <= q)%N ->
    (holder_constant (B b (radius p)) (grad U f w : T -> TH) delta < +oo)%E.
  move=> hw hp.
  exact: (@regularity_holder_jet_zero_compact R m H _ hH U (grad U f w) delta
    (hJet w hw) (B b (radius p)) (@euclidean_inner_closed_ball_compact R m b (radius p))
    (hBallU p hp)).
pose G p (w : seq 'I_m) :=
  scaled (grad U f w) (B b (radius p.-1)) tau delta.
have hGfin w p : (size w < q)%N -> (p.-1 <= q)%N -> G p w \is a fin_num.
  move=> hw hp.
  have h0 : (0 <= G p w)%E.
    apply: le_trans (_ : ((NH (grad U f w b))%:E <= _)%E); first by rewrite lee_fin inner_norm_nonnegative.
    exact: (@ho_scaled_norm_ge_value R T TH NH (grad U f w) (B b (radius p.-1)) tau delta b (hCenter p.-1 hp)).
  rewrite ge0_fin_numE //.
  exact: mk2_6_27_scaled_ball_finite (hBallU p.-1 hp) (hJet w hw).
have hMax p := @mk2_6_27_coordinate_word_max R m p.-1 (fun w => fine (G p w)).
pose N p := sval (constructive_indefinite_description (hMax p)).
have hN p := svalP (constructive_indefinite_description (hMax p)).
have hGrad w : (size w < q)%N ->
    (G (size w).+1 w <= (N (size w).+1)%:E)%E.
  move=> hw; rewrite -[leLHS](fineK (hGfin w (size w).+1 hw (ltnW hw))) lee_fin.
  exact: (hN (size w).+1).2.1 w erefl.
exists N; split=> [p |]; first exact: (hN p).1.
split; first exact: hGrad.
split.
  move=> E hE hOuter hq; apply: (hN 1%N).2.2 hE _=> w hw.
  move: hw=> /eqP; rewrite size_eq0=> /eqP ->.
  have hFin := hGfin [::] 1%N hq (leq0n q).
  rewrite -lee_fin fineK //.
  apply: le_trans _ hOuter.
  exact: ho_scaled_norm_le (hBall 0%N (leq0n q)) (ltW ht) htr hd.
pose Aweight j := a0 j + real_power tau delta * a1 j.
apply: (@mk2_6_27_tower_weighted_bound R N Aweight O q tau Gamma a ht (ltW hGamma) ha)
  => [p | j | | |]; try exact: (hN p).1; try exact: hO0; try exact: hCoeff.
  exact: addr_ge0 (ha0 j) (mulr_ge0 (real_power_nonnegative tau delta) (ha1 j)).
move=> p /andP [hp0 hpq].
pose K := B b (radius p.-1).
pose L := B b (radius p).
have hP : (p <= q)%N := ltnW hpq.
have hPrev : (p.-1 <= q)%N := leq_trans (leq_pred p) hP.
have hK : K `<=` K0 := hBall p.-1 hPrev.
have hKU := hBallU p.-1 hPrev.
have hKc := hCenter p.-1 hPrev.
have eGap : radius p.-1 - radius p = tau.
  by have e := hgap p.-1; rewrite (prednK hp0) in e.
have hInner : 0 < radius p := lt_le_trans hr (hRadius p hP).1.
have hPair : radius p < radius p.-1 by rewrite -subr_gt0 eGap.
have hHolderK : elliptic_coefficient_holder_bound K A delta h.
  split; first exact: hHolder.1.
  by move=> x y hx hy; apply: hHolder.2; exact: hK.
have hSmallK : real_power (radius p.-1) delta * h <= eps.
  apply: le_trans _ hSmall.
  exact: (@ler_wpM2r R h hHolder.1 _ _ (real_power_monotone
    (le_trans (ltW hr) (hRadius p.-1 hPrev).1) (ltW (hRadius p.-1 hPrev).2) hd)).
pose E := Gamma * (tau^-1 * N p + O p +
  \sum_(j < p) ('C(p,j))%:R * (N (val j).+1 * Aweight (p-j)%N)).
have hE : 0 <= E.
  apply: mulr_ge0 (ltW hGamma) _.
  apply: addr_ge0 (addr_ge0 (mulr_ge0 _ (hN p).1) (hO0 p)) _.
    by rewrite invr_ge0 ltW.
  apply: sumr_ge0=> j _; apply: mulr_ge0 (ler0n R _) _.
  apply: mulr_ge0 (hN (val j).+1).1 _.
  exact: addr_ge0 (ha0 _) (mulr_ge0 (real_power_nonnegative tau delta) (ha1 _)).
apply: (hN p.+1).2.2 hE _=> w hw.
change (size w = p) in hw.
case/lastP: w hw => [|s i] hLen.
  by move: hp0; rewrite -hLen.
pose w := rcons s i.
have hwp : size w = p := hLen.
have hLenS : size s = p.-1 by rewrite -hLen size_rcons.
have hLenSucc : (size s).+1 = p by rewrite hLenS prednK.
have hwpq : (size w < q)%N by rewrite hwp.
have hc1 : norm_class GX GY U f (size s).+2.
  apply: norm_class_lower hf.1; by rewrite hLenS (prednK hp0).
have predWeak n j : (j < n)%N -> (j <= n.-1)%N by case: n.
have hpPred : (p <= q.-1)%N := predWeak q p hpq.
have hC u v : norm_class GX GS U (fun z => (A z [tuple u; v] : R^o)) p.
  exact: norm_class_lower hpPred (hA u v).
have hS' : norm_class GX GH U Om p := norm_class_lower hpPred hO.
have hC' u v : norm_class GX GS U (fun z => (A z [tuple u; v] : R^o)) (size s).+1.
  by rewrite hLenSucc.
have hO' : norm_class GX GH U Om (size s).+1 by rewrite hLenSucc.
have hStep := hInterior U A f Om hU s i b (radius p) (radius p.-1) h hInner hPair hKU
  (fun x hx => hW x (hK x hx)) hHolderK hSmallK hc1 hC' hO'
  (hGradH w p.-1 hwpq hPrev) hEq.
rewrite eGap in hStep.
have hPrevSize : (size s < q)%N by rewrite hLenS; exact: leq_ltn_trans (leq_pred p) hpq.
have hPrevGrad := hGrad s hPrevSize.
rewrite /G hLenS (prednK hp0) in hPrevGrad.
have hFw : norm_class GX GY U f (size w).+1 by rewrite hwp -hLenSucc.
have hAw u v : norm_class GX GS U (fun z => (A z [tuple u; v] : R^o)) (size w).
  by rewrite hwp.
have hOw : norm_class GX GH U Om (size w) by rewrite hwp.
pose W := O p + \sum_(j < p) ('C(p,j))%:R * (Aweight (p-j)%N * N (val j).+1).
have hFlux : (scaled (flux U A f Om w) K tau delta <= W%:E)%E.
  suff hF : (scaled (flux U A f Om w) K tau delta <=
      (O p + \sum_(j < size w) ('C(size w,j))%:R *
        (Aweight (size w-j)%N * N (val j).+1))%:E)%E by rewrite hwp in hF.
  apply: (@mk2_6_27_flux_scaled_sum R m k U A f Om hU w dA hFw hAw hOw
    _ K tau delta b a0 a1 (fun j => N j.+1) (O p) hKc hKU ht).
  - by move=> v x u z hv hx; apply: hDA=> //; exact: leq_ltn_trans hv hwpq.
  - by move=> v _; split.
  - by move=> v x hv hx; apply: hAnorm; [exact: leq_ltn_trans hv hwpq | exact: hK].
  - by move=> v x y hv hx hy; apply: hAholder; [exact: leq_ltn_trans hv hwpq | exact: hK | exact: hK].
  - move=> choice hProper.
    pose v := @mk2_6_21_selected_word m w choice.
    pose z := @mk2_6_21_selected_word m w (selection_flip (size w) choice).
    have hPartition : (size v + size z)%N = p.
      rewrite -hwp /v /z !mk2_6_21_selected_word_size -size_cat.
      exact/eqP/selection_partition_size.
    have hlt : (size v < p)%N.
      by rewrite -hPartition -{1}(addn0 (size v)) ltn_add2l lt0n size_eq0.
    have hvq := ltn_trans hlt hpq.
    apply: le_trans _ (hGrad v hvq).
    have hSub : K `<=` B b (radius (size v)).
      move=> x hx; exact: le_trans hx (hRadiusMono _ _ (predWeak p (size v) hlt)).
    exact: (@ho_scaled_norm_le R T TH NH (grad U f v) K (B b (radius (size v)))
      tau tau delta hSub (ltW ht) (lexx _) hd).
  - have hLoadBound := hOm w hwpq.
    rewrite hwp in hLoadBound; apply: le_trans _ hLoadBound.
    exact: (@ho_scaled_norm_le R T TH NH (source U Om w) K K0
      tau tau delta hK (ltW ht) (lexx _) hd).
have hEpos : (0 <= tau%:E)%E by rewrite lee_fin ltW.
have hGammapos : (0 <= Gamma%:E)%E by rewrite lee_fin ltW.
have hTotal := le_trans hStep (lee_wpmul2l hGammapos
  (leeD hPrevGrad (lee_wpmul2l hEpos hFlux))).
have hFin := hGfin w p.+1 hwpq hP.
change (fine (G p.+1 w) <= E).
have hStepReal : tau * fine (G p.+1 w) <= Gamma * (N p + tau * W).
  have hTotal' : (tau%:E * G p.+1 w <= Gamma%:E * ((N p)%:E + tau%:E * W%:E))%E := hTotal.
  rewrite -[G p.+1 w](fineK hFin) in hTotal'.
  change (is_true ((tau * fine (G p.+1 w))%:E <= (Gamma * (N p + tau * W))%:E)%E) in hTotal'.
  by move: hTotal'; rewrite lee_fin.
have hMul : tau * E = Gamma * (N p + tau * W).
  have eSum : (\sum_(j < p) ('C(p,j))%:R * (N (val j).+1 * Aweight (p-j)%N)) =
      \sum_(j < p) ('C(p,j))%:R * (Aweight (p-j)%N * N (val j).+1).
    by apply: eq_bigr=> j _; rewrite [N _ * _]mulrC.
  have e : tau * tau^-1 = 1 by rewrite mulfV // gt_eqF.
  rewrite /E eSum -addrA -/W mulrCA mulrDr mulrA e mul1r.
  by [].
by move: hStepReal; rewrite -hMul (ler_pM2l ht).
Qed.
End LinearTowerBalls.
