(** MK2.tex, lem:H, proof, ll. 2399–2447, with Federer (1969),
    5.2.14, p. 552, and 5.2.1, p. 532: the local estimates on small
    balls U(z, rho) inside the domain W of a weak solution g.
    - [ho_open_ball_subset], [ho_closed_ball_subset]: balls about
      points of B(b, r) with radius at most r' - r lie in U(b, r'),
      respectively B(b, r');
    - [ho_class_zero_open_subset]: restriction of class 0 to an open
      subset (Federer 3.1.1, p. 209);
    - [ho_l2_le_of_le]: pointwise domination preserves an upper bound
      of |.|_{z,rho} (Federer 2.4.12, pp. 86–87);
    - [ho_pointwise_l2_bound]: MK2 l. 2434: if
      |F(y)| <= |F(x)| + gamma for x in U(z, rho), then
      |F(y)| <= (alpha(m) rho^m)^(-1/2) |F|_{z,rho} + gamma;
    - [ho_point_holder]: 5.2.14 on U(z, rho) bounds h_delta(Dg) on
      B(z, rho/2), and then |Dg| on B(z, rho/2), in terms of an upper
      bound N of |Dg|_{z,rho} and of h_delta(S | B(z, rho)). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity GrassmannAbbreviations FiniteCoordinates
  ScalarInnerProduct
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanBallVolume MeasureUP
  MeasureRestriction PartialFunctionUP PartialFunctionBasic CoveringFamilyUP
  MetricClosedBalls SymmetricForms SymmetricOperatorNorm
  CurrentMapDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower NormClassZeroArithmetic
  MeasurableFunctionUP EllipticWeakRestrictedData
  HolderConstant EllipticInwardBalls EllipticTestGradient EllipticL2
  EllipticSystemForms EllipticWeakSystems FrozenSystemStatements
  BallL2Comparisons Federer5214Lemmas HolderConstantCalculus
  DifferenceQuotientBasics RegularityBasicEstimate RegularityEquationRestrict
  RegularityHolderStep EllipticLocalMeasurability NormOpenDomainLaws
  InnerNormInequalities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoInteriorLocal.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation nu b r := (measure_restrict mu (metric_open_ball b r)).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation alpha := (euclidean_unit_ball_volume R m).

(** Source for [ho_open_ball_subset]: MK2 lem:H, proof, l. 2399:
    U(z, rho) lies in U(b, r') for z in B(b, r) and rho <= r' - r. *)
Lemma ho_open_ball_subset (b z : T) (r r' rho : R) :
  B b r z -> rho <= r' - r -> U z rho `<=` U b r'.
Proof.
move=> hz hrho x hx; rewrite /metric_open_ball /=.
apply: le_lt_trans (metric_triangle b z x) _.
have : mdist b z + mdist z x < r + rho by exact: ler_ltD.
by move=> h; apply: lt_le_trans h _; rewrite -lerBrDl.
Qed.

(** Source for [ho_closed_ball_subset]: MK2 lem:H, proof, l. 2399:
    B(z, rho) lies in B(b, r') for z in B(b, r) and rho <= r' - r. *)
Lemma ho_closed_ball_subset (b z : T) (r r' rho : R) :
  B b r z -> rho <= r' - r -> B z rho `<=` B b r'.
Proof.
move=> hz hrho x hx; rewrite /metric_closed_ball /=.
apply: le_trans (metric_triangle b z x) _.
apply: le_trans (lerD hz hx) _.
by rewrite -lerBrDl.
Qed.

(** Source for [ho_class_zero_open_subset]: Federer 3.1.1, p. 209:
    a map of class 0 on W is of class 0 on each subset W' of W all of
    whose points are interior to W'. *)
Lemma ho_class_zero_open_subset (W W' : set X) (S : X -> H) :
  norm_class_zero NX NH W S -> W' `<=` W ->
  (forall y, W' y -> norm_domain_interior NX W' y) ->
  norm_class_zero NX NH W' S.
Proof.
move=> hS hWW hint a ha; split; first exact: hint.
move=> e he; have [_ hc] := hS a (hWW a ha).
have [d [hd hdS]] := hc e he; exists d; split=> // v hv hnv.
exact: hdS (hWW _ hv) hnv.
Qed.

(** Source for [ho_l2_le_of_le]: Federer 2.4.12, pp. 86–87, and
    5.2.1, p. 532: |F| <= |G| on U(z, rho) and |G|_{z,rho} <= N give
    |F|_{z,rho} <= N. *)
Lemma ho_l2_le_of_le (F G : X -> H) (z : T) (rho N : R) :
  is_measure_measurable_function (nu z rho) (Ht F) ->
  is_measure_measurable_function (nu z rho) (Ht G) ->
  (forall x, U z rho x -> NH (F x) <= NH (G x)) ->
  (elliptic_ball_l2_norm z rho (Ht G) <= N%:E)%E ->
  (elliptic_ball_l2_norm z rho (Ht F) <= N%:E)%E.
Proof.
move=> hF hG hFG hN.
have hn := measure_restrict_is_measure hm (U z rho).
have h0 : (0 <= elliptic_ball_l2_norm z rho (Ht G))%E.
  exact: elliptic_l2_norm_nonnegative hn hG.
move: hN h0; case hg: (elliptic_ball_l2_norm z rho (Ht G))=> [g| |] //=.
move=> hgN _.
apply: le_trans (_ : ((1 * g)%:E <= N%:E)%E); last by rewrite mul1r.
apply: elliptic_ball_l2_dominated ler01 hF hG hg _.
by move=> x hx; rewrite mul1r; exact: hFG.
Qed.

(** Source for [ho_pointwise_l2_bound]: MK2 lem:H, proof, l. 2434,
    with Federer 2.4.12, pp. 86–87: if |F(y)| <= |F(x)| + gamma for
    every x in U(z, rho), then
    |F(y)| <= (alpha(m) rho^m)^(-1/2) |F|_{z,rho} + gamma. *)
Lemma ho_pointwise_l2_bound (F : X -> H) (z y : T) (rho L gam : R) :
  0 < rho ->
  is_measure_measurable_function (nu z rho) (Ht F) ->
  (elliptic_ball_l2_norm z rho (Ht F) <= L%:E)%E ->
  (forall x, U z rho x -> NH (F y) <= NH (F x) + gam) ->
  NH (F y) <= L / Num.sqrt (alpha * rho ^+ m) + gam.
Proof.
move=> hr hF hL hy.
have hV : 0 < Num.sqrt (alpha * rho ^+ m).
  rewrite sqrtr_gt0 mulr_gt0 ?exprn_gt0 //.
  exact: (euclidean_unit_ball_volumeE R m).2.
have hn := measure_restrict_is_measure hm (U z rho).
have h0 : (0 <= elliptic_ball_l2_norm z rho (Ht F))%E.
  exact: elliptic_l2_norm_nonnegative hn hF.
move: hL h0; case hg: (elliptic_ball_l2_norm z rho (Ht F))=> [g| |] //=.
rewrite !lee_fin=> hgL hg0.
have hL0 : 0 <= L := le_trans hg0 hgL.
have [ha|ha] := leP (NH (F y) - gam) 0.
  by rewrite -lerBlDr; apply: le_trans ha _; rewrite divr_ge0 // ltW.
set a := NH (F y) - gam in ha.
have hMeas := @elliptic_restricted_continuous_field_measurable R m R^o _ hS
  setT (U z rho) (fun _ => (1 : R^o)) (fun _ _ => Logic.I)
  (@norm_class_zero_constant R X R^o _ _ (inner_norm_real_norm hS) setT 1
    (fun a _ => norm_full_domain_interior _ a)).
have hD x : U z rho x ->
    inner_norm hS ((fun _ : X => (1 : R^o)) x) <= a^-1 * NH (F x).
  move=> hx; rewrite scalar_inner_normE normr1 ler_pdivlMl // mulr1.
  by rewrite /a lerBlDr; exact: hy.
have hai : 0 <= a^-1 by rewrite invr_ge0 ltW.
have h := @elliptic_ball_l2_dominated R m R^o H _ _
  hS hH (fun _ => 1) F z rho a^-1 g hai hMeas hF hg hD.
rewrite elliptic_ball_l2_unit // lee_fin in h.
rewrite -lerBlDr -/a ler_pdivlMr //.
by apply: le_trans hgL; move: h; rewrite ler_pdivlMl.
Qed.

(** Source for [ho_point_holder]: MK2 lem:H, proof, ll. 2423–2447,
    with Federer 5.2.14, p. 552, on U(z, rho): an upper bound N of
    |Dg|_{z,rho} and h_delta(S | B(z, rho)) <= sigma1 give
    h_delta(Dg | B(z, rho/2)) <= beta with
    beta = max(Gamma, 0) (N + rho^(m/2+delta) sigma1)
             / (rho/2)^(m/2+delta),
    and |Dg| <= (alpha(m) (rho/2)^m)^(-1/2) N + rho^delta beta on
    B(z, rho/2). *)
Lemma ho_point_holder (c M delta eps Gamma : R) (A : X -> S_m H R^o 2)
    (S : X -> H) (g : X -> Y) (W : set X) (z : T) (rho h N sigma1 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps Gamma ->
  0 < rho -> 0 < delta -> U z rho `<=` W ->
  (forall y, W y -> norm_domain_interior NX W y) ->
  norm_class GX GY W g 1%N ->
  (holder_constant (W : set T) (D W g : T -> TH) delta < +oo)%E ->
  (holder_constant (B z rho) (S : T -> TH) delta <= sigma1%:E)%E ->
  is_strong_ellipticity_bound (A z) c ->
  (symmetric_operator_norm GH.1 NR (A z) <= M%:E)%E ->
  elliptic_coefficient_holder_bound (B z rho) A delta h ->
  real_power rho delta * h <= eps ->
  regularity_weak_equation W A S g ->
  (elliptic_ball_l2_norm z rho (Ht (D W g)) <= N%:E)%E ->
  let beta := Num.max Gamma 0 *
    (N + real_power rho (m%:R / 2 + delta) * sigma1) /
    real_power (rho / 2) (m%:R / 2 + delta) in
  (holder_constant (B z (rho / 2)) (D W g : T -> TH) delta <= beta%:E)%E /\
  forall y, B z (rho / 2) y ->
    NH (D W g y) <= N / Num.sqrt (alpha * (rho / 2) ^+ m) +
      real_power rho delta * beta.
Proof.
move=> h5214 hr hd hsub hWint hg hHolD hSH hEll hAb hHol hEps hEq hN beta.
have hInt t y : U z t y -> norm_domain_interior NX (U z t) y.
  exact: elliptic_euclidean_ball_interior.
have hr2 : 0 < rho / 2 by rewrite divr_gt0.
have hr2r : rho / 2 < rho by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
have hg0 : norm_class GX GY (U z rho) g 1%N.
  exact: norm_class_one_open_subset hg hsub (@hInt rho).
have hAgree x : U z rho x -> D (U z rho) g x = D W g x.
  by move=> hx; exact: current_map_differential_open_subset hg hsub
    (hInt rho x hx).
have hDC0 := elliptic_gradient_hilbert_continuous hg0.
have hDCW := elliptic_gradient_hilbert_continuous hg.
have hDM0 := @elliptic_ball_l2_from_class_zero R m H Q hH (U z rho)
  (D (U z rho) g) z rho (fun x hx => hx) hDC0.
have hDMW := @elliptic_ball_l2_from_class_zero R m H Q hH W
  (D W g) z rho hsub hDCW.
have hN0 : (elliptic_ball_l2_norm z rho (Ht (D (U z rho) g)) <= N%:E)%E.
  apply: ho_l2_le_of_le hDM0 hDMW _ hN.
  by move=> x hx; rewrite hAgree.
have hN00 : (0 <= elliptic_ball_l2_norm z rho (Ht (D (U z rho) g)))%E.
  exact: elliptic_l2_norm_nonnegative
    (measure_restrict_is_measure hm (U z rho)) hDM0.
have hHolD0 :
    (holder_constant (U z rho) (D (U z rho) g : T -> TH) delta < +oo)%E.
  rewrite (holder_constant_agree (S := U z rho) (g := (D W g : T -> TH))) //.
  exact: le_lt_trans (holder_constant_subset _ _ hsub) hHolD.
have hSfin : (holder_constant (B z rho) (S : T -> TH) delta < +oo)%E.
  exact: le_lt_trans hSH (ltry _).
have hCoef : exists h', real_power rho delta * h' <= eps /\
    elliptic_coefficient_holder_bound (B z rho) A delta h'.
  by exists h.
have hEq0 := (regularity_ball_weak_equation A S g z rho).1
  (regularity_weak_equation_restrict hsub (@hInt rho) hWint hg hEq).
have hMain := h5214 z rho g S A hr hg0 hHolD0 hSfin hCoef hEll hAb hEq0
  (rho / 2) hr2 hr2r.
have hrr : rho - rho / 2 = rho / 2.
  by rewrite [X in X - _](splitr rho) addrK.
rewrite hrr in hMain.
have hBr : B z (rho / 2) `<=` U z rho.
  by move=> x hx; exact: le_lt_trans hx hr2r.
have hHolB : (holder_constant (B z (rho / 2)) (D W g : T -> TH) delta <=
    beta%:E)%E.
  rewrite -(holder_constant_agree (S := B z (rho / 2))
    (f := (D (U z rho) g : T -> TH))); last first.
    by move=> x hx; exact: hAgree x (hBr x hx).
  set P0 := real_power (rho / 2) (m%:R / 2 + delta) in hMain *.
  set P1 := real_power rho (m%:R / 2 + delta) in hMain *.
  have hP0 : 0 < P0 by exact: real_power_gt0.
  have hP1 : 0 <= P1 := real_power_nonnegative _ _.
  set hSv := holder_constant (B z rho) (S : T -> TH) delta in hMain hSH.
  set N0 := elliptic_ball_l2_norm z rho (Ht (D (U z rho) g)) in hMain hN0 hN00.
  have hSv0 : (0 <= hSv)%E := holder_constant_nonnegative _ _ _.
  have hZ0 : (0 <= N0 + P1%:E * hSv)%E by rewrite adde_ge0 // mule_ge0.
  have hP1e : (0 <= P1%:E)%E by rewrite lee_fin.
  have hZ : (N0 + P1%:E * hSv <= (N + P1 * sigma1)%:E)%E.
    rewrite EFinD; apply: leeD; first exact: hN0.
    by rewrite EFinM; exact: lee_pmul hP1e hSv0 (lexx _) hSH.
  have hmax : (Gamma%:E <= (Num.max Gamma 0)%:E)%E.
    by rewrite lee_fin le_max lexx.
  have hmax0 : (0 <= (Num.max Gamma 0)%:E)%E.
    by rewrite lee_fin le_max lexx orbT.
  have hG : (Gamma%:E * (N0 + P1%:E * hSv) <=
      (Num.max Gamma 0 * (N + P1 * sigma1))%:E)%E.
    apply: le_trans (lee_wpmul2r hZ0 hmax) _.
    rewrite (EFinM (Num.max Gamma 0)).
    exact: lee_pmul hmax0 hZ0 (lexx _) hZ.
  apply: regularity_ereal_scale_bound hP0 (holder_constant_nonnegative _ _ _)
    _.
  exact: le_trans hMain hG.
split=> // y hy.
have [hb0 hbH] := holder_constant_finite_bound hHolB.
have hDM2 := @elliptic_ball_l2_from_class_zero R m H Q hH W
  (D W g) z (rho / 2) (fun x hx => hsub x (lt_trans hx hr2r)) hDCW.
have hN2 : (elliptic_ball_l2_norm z (rho / 2) (Ht (D W g)) <= N%:E)%E.
  apply: le_trans hN; apply: elliptic_ball_l2_inclusion _ hDMW.
  by move=> x hx; exact: lt_trans hx hr2r.
apply: ho_pointwise_l2_bound hr2 hDM2 hN2 _ => x hx.
have hxB : B z (rho / 2) x by exact: ltW.
have hdist : mdist y x <= rho.
  apply: le_trans (metric_triangle y z x) _.
  rewrite metric_sym (splitr rho); apply: lerD=> //; exact: ltW.
have h1 := hbH y x hy hxB.
rewrite inner_metric_distanceE in h1.
have h2 : NH (D W g y) <= NH (D W g y - D W g x) + NH (D W g x).
  by rewrite -{1}(subrK (D W g x) (D W g y)); exact: inner_norm_triangle.
rewrite addrC; apply: le_trans h2 _; apply: lerD=> //.
apply: le_trans h1 _; rewrite mulrC; apply: ler_wpM2r=> //.
exact: real_power_monotone (mdist_ge0 _ _) hdist hd.
Qed.
End HoInteriorLocal.
