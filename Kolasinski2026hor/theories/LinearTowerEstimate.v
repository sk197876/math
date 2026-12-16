(** MK2, Lemma 6.27(g), p. 27. The nested-ball recurrence applied to
    the full quantitative estimate. *)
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
  RealPower HolderConstant HoStatement HoScaledNormLaws
  ContinuousMultilinearSealed ContinuousMultilinearNorm NormMetric EllipticL2.
From MK2 Require Import LegendreSet FluxRecursion CoordinateLeibniz
  LinearTowerBalls TowerRadii TowerSumFull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearTowerEstimate.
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
Local Notation scaled := (@ho_scaled_norm R T TH NH).

Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX (inner_norm hY) GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX (inner_norm hY) GX GY).
Local Notation JM j := (real_norm_metric_space (continuous_multilinear_norm_is_norm GY (hZ j))).
Local Notation jet U f j K t delta :=
  (@ho_scaled_norm R T (JM j) (ZN j) (regularity_jet hY U f j) K t delta).

(** The estimate of 6.27(g), with the coefficient and load norms
    supplied by bounds for the coordinate derivatives. Full operator
    norms of the data may be used for those bounds. *)
Theorem mk2_6_27_linear_quantitative (c M delta : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps, 0 < eps /\
  forall q, (0 < q)%N ->
  exists Gamma, 0 < Gamma /\
  forall (U : set X) (A : X -> S_m H R^o 2) (f : X -> Y) (Om : X -> H)
      (hU : forall x, U x -> norm_domain_interior NX U x),
  forall (b : T) (K0 : set T) r rho h (dA : seq 'I_m -> X -> F) a0 a1 O G,
    0 < r -> r < rho -> V b rho `<=` U -> V b rho `<=` K0 ->
    (forall x, K0 x -> mk2_6_19_W c M (A x)) ->
    elliptic_coefficient_holder_bound K0 A delta h ->
    real_power rho delta * h <= eps ->
    @open (real_norm_metric_space GX) U ->
    (forall x, U x -> is_strongly_elliptic_form (A x)) ->
    is_holder_jet_class hY U f 1 delta ->
    (forall u v : H, is_holder_jet_class hS U
      (fun z => (A z [tuple u; v] : R^o)) q.-1 delta) ->
    is_holder_jet_class hH U Om q.-1 delta ->
    regularity_weak_equation U A Om f ->
    (forall w x (u v : H), (size w < q)%N -> U x ->
      elliptic_form_value (dA w x) u v =
        regularity_partial hS U (fun z => (A z [tuple u; v] : R^o)) w x) ->
    (forall i, 0 <= a0 i) -> (forall i, 0 <= a1 i) -> (forall i, 0 <= O i) -> 0 <= G ->
    (forall w x, (size w < q)%N -> K0 x ->
      (opnorm (dA w x) <= (a0 (size w))%:E)%E) ->
    (forall w x y, (size w < q)%N -> K0 x -> K0 y ->
      (opnorm (dA w x - dA w y)%R <=
       (a1 (size w) * real_power (mdist x y) delta)%:E)%E) ->
    (forall w, (size w < q)%N ->
      (scaled (source U Om w) K0 rho delta <= (O (size w))%:E)%E) ->
    (scaled (grad U f [::]) K0 rho delta <= G%:E)%E ->
    let Ac := \sum_(i < q | (0 < i)%N) rho ^+ (val i) * (a0 i + real_power rho delta * a1 i) in
    let Oc := \sum_(i < q) rho ^+ (val i) * O i in
    ((\sum_(p < q) (rho ^+ (val p))%:E * jet U f p.+1 (B b r) rho delta) <=
      (Gamma * (rho/(rho-r))^+q * (1+Ac)^+q * (G+Oc))%:E)%E.
Proof.
move=> hm hc hcM hd hd1.
have [eps [gamma [heps [hgamma hBalls]]]] :=
  @mk2_6_27_tower_on_balls R m k c M delta hm hc hcM hd hd1.
exists eps; split=> // q hq.
pose dim := ((m%:R : R)^+q)^+2.
pose family := 1 + gamma * (1 + 2 ^+ q).
pose Gamma := dim * (q.+1%:R)^+q * family^+q.
have hdim : 0 < dim by rewrite /dim !exprn_gt0 // ltr0n.
have hfamily : 0 < family.
  rewrite /family addrC; apply: ltr_wpDl (ltr01 : (0 : R) < 1).
  exact: mulr_ge0 (ltW hgamma) (addr_ge0 ler01 (exprn_ge0 _ (ler0n R 2))).
exists Gamma; split; first by rewrite /Gamma !mulr_gt0 // !exprn_gt0 // ltr0n.
move=> U A f Om hU b K0 r rho h dA a0 a1 O G hr hrr hBU hBK hW hHolder hs hOpen hStrong hF1 hA hO hEq
  hDA ha0 ha1 hO0 hG hAnorm hAholder hLoad hInit.
pose Ac := \sum_(i < q | (0 < i)%N) rho ^+ (val i) * (a0 i + real_power rho delta * a1 i).
pose Oc := \sum_(i < q) rho ^+ (val i) * O i.
change (is_true ((\sum_(p < q) (rho ^+ (val p))%:E * jet U f p.+1 (B b r) rho delta) <=
      (Gamma * (rho/(rho-r))^+q * (1+Ac)^+q * (G+Oc))%:E)%E).
have [hF _] := @mk2_6_27_linear_qualitative R m k U A f Om hU q.-1 delta
  hm hd hd1 hOpen hStrong hA hO hF1 hEq.
rewrite (prednK hq) in hF.
pose tau := (rho-r) / q.+1%:R.
have [ht [htr [_ [_ [_ hRadius]]]]] := @mk2_6_27_tower_gap_laws R rho r q hr hrr.
have hP := @real_power_monotone R tau rho delta (ltW ht) htr hd.
have hRho : 0 < rho := lt_trans hr hrr.
have hAc : 0 <= Ac.
  apply: sumr_ge0=> i _; apply: mulr_ge0 (exprn_ge0 _ (ltW hRho)) _.
  exact: addr_ge0 (ha0 _) (mulr_ge0 (real_power_nonnegative rho delta) (ha1 _)).
have hOc : 0 <= Oc.
  apply: sumr_ge0=> i _; exact: mulr_ge0 (exprn_ge0 _ (ltW hRho)) (hO0 _).
have hLoadTau w : (size w < q)%N ->
    (scaled (source U Om w) K0 tau delta <= (O (size w))%:E)%E.
  move=> hw; apply: le_trans _ (hLoad w hw).
  exact: (@ho_scaled_norm_le R T TH NH (source U Om w) K0 K0
    tau rho delta (fun x hx=> hx) (ltW ht) htr hd).
have hCoeff i : (0 < i < q)%N -> tau ^+ i * (a0 i + real_power tau delta * a1 i) <= Ac.
  move/andP=> [hi0 hi].
  have hA0 : 0 <= a0 i + real_power tau delta * a1 i.
    exact: addr_ge0 (ha0 i) (mulr_ge0 (real_power_nonnegative tau delta) (ha1 i)).
  have hWeighted := ler_pM (exprn_ge0 i (ltW ht)) hA0 (lerXn2r _ (ltW ht) (ltW hRho) htr)
    (lerD (lexx _) (ler_wpM2r (ha1 i) hP)).
  apply: le_trans hWeighted _.
  pose j := Ordinal hi.
  rewrite /Ac (bigD1 j) //= lerDl.
  apply: sumr_ge0=> l _.
  exact: mulr_ge0 (exprn_ge0 _ (ltW hRho))
    (addr_ge0 (ha0 _) (mulr_ge0 (real_power_nonnegative rho delta) (ha1 _))).
have [N [hN [hGrad [hBase hBound]]]] :=
  hBalls U A f Om hU q b K0 r rho h dA a0 a1 O Ac hr hrr hBU hBK hW hHolder hs hF (fun u v => (hA u v).1) hO.1 hEq
    hDA ha0 ha1 hO0 hAc hAnorm hAholder hLoadTau hCoeff.
have hFull := @mk2_6_27_tower_sum_full R m k U f b r rho delta q N
  hm hr hrr hd (ltW hd1) hBU hF.1 hN hGrad.
have hLoadSum : (\sum_(i < q) tau ^+ (val i) * O i) <= Oc.
  apply: ler_sum=> i _.
  exact: (@ler_wpM2r R (O i) (hO0 i) _ _ (lerXn2r _ (ltW ht) (ltW hRho) htr)).
have hBaseBound := lerD (hBase G hG hInit hq) hLoadSum.
pose C := 1 + gamma * (1 + 2 ^+ q * Ac).
have hC0 : 0 <= C.
  rewrite /C; apply: addr_ge0 ler01 (mulr_ge0 (ltW hgamma) _).
  exact: addr_ge0 ler01 (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) hAc).
have hC : C <= family * (1+Ac).
  have e : family * (1+Ac) - C = Ac + gamma * (2 ^+ q + Ac) by rewrite /family /C; ring.
  rewrite -subr_ge0 e.
  exact: addr_ge0 hAc (mulr_ge0 (ltW hgamma) (addr_ge0 (exprn_ge0 _ (ler0n R 2)) hAc)).
have hEnergyBase : 0 <= N 1%N + \sum_(i < q) tau ^+ (val i) * O i.
  apply: addr_ge0 (hN _) _.
  apply: sumr_ge0=> i _; exact: mulr_ge0 (exprn_ge0 _ (ltW ht)) (hO0 _).
have hScaled := ler_pM (exprn_ge0 q hC0) hEnergyBase
  (lerXn2r _ hC0 (le_trans hC0 hC) hC) hBaseBound.
have hSum := le_trans hBound hScaled.
apply: le_trans hFull _.
rewrite lee_fin.
have hWeight : 0 <= dim * (rho/tau)^+q.
  exact: mulr_ge0 (ltW hdim) (exprn_ge0 _ (divr_ge0 (ltW hRho) (ltW ht))).
apply: le_trans (@ler_wpM2l R _ hWeight _ _ hSum) _.
rewrite /Gamma hRadius !exprMn.
match goal with
| |- is_true (?a <= ?b) => replace a with b by ring
end.
exact: lexx.
Qed.
End LinearTowerEstimate.
