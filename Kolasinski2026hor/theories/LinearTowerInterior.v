(** MK2, Lemma 6.27(g), p. 27. The interior estimate on two
    successive balls for a coordinate word of the solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts ScalarInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormRegularity NormClassOneUP NormRegularityOperations
  NormDifferentialUP CurrentMapDifferential
  RegularityStatement RegularityJetPartials RegularityOmegaClasses RegularityLinearCalculus
  RegularityEquationAll RegularityEquationRestrict RegularityHolderTwoLocal
  DifferenceQuotientBasics EllipticInwardBalls
  SymmetricForms FrozenSystemStatements
  CoveringFamilyUP MetricClosedBalls RealPower HolderConstant HolderConstantCalculus
  HoStatement HoScaledNormLaws HoStepEstimate.
From MK2 Require Import LegendreSet HigherOrderEstimates FluxRecursion CoordinateRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearTowerInterior.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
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
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).

Local Notation part V f s := (regularity_partial hY V f s).
Local Notation flux U A f Om s := (@mk2_6_20_flux R m k U A f Om s).
Local Notation scaled := (@ho_scaled_norm R T TH NH).

(** The recurrence for one word before taking the maximum over
    the words of the same length. All the derivatives here are
    formed on the original solution domain U. *)
Theorem mk2_6_27_coordinate_interior_step (c M delta : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps Gamma, 0 < eps /\ 0 < Gamma /\
  forall (U : set X) (A : X -> S_m H R^o 2) (f : X -> Y) (Om : X -> H)
      (hU : forall x, U x -> norm_domain_interior NX U x),
  forall (s : seq 'I_m) (i : 'I_m) b r r' h,
    0 < r -> r < r' -> B b r' `<=` U ->
    (forall x, B b r' x -> mk2_6_19_W c M (A x)) ->
    elliptic_coefficient_holder_bound (B b r') A delta h ->
    real_power r' delta * h <= eps ->
    norm_class GX GY U f (size s).+2 ->
    (forall sigma xi : H, norm_class GX GS U
      (fun z => (A z [tuple sigma; xi] : R^o)) (size s).+1) ->
    norm_class GX GH U Om (size s).+1 ->
    (holder_constant (B b r')
      (D U (part U f (rcons s i)) : T -> TH) delta < +oo)%E ->
    regularity_weak_equation U A Om f ->
    let tau := r' - r in
    (tau%:E * scaled (D U (part U f (rcons s i))) (B b r) tau delta <=
      Gamma%:E * (scaled (D U (part U f s)) (B b r') tau delta +
        tau%:E * scaled (flux U A f Om (rcons s i)) (B b r') tau delta))%E.
Proof.
move=> hm hc hcM hd hd1.
have [eps [Gamma [heps [hGamma hInterior]]]] :=
  @mk2_6_25_weighted_interior R m k c M delta hm hc hcM hd hd1.
exists eps, Gamma; split=> //; split=> // U A f Om hU s i b r r' h hr hrr' hBU hW hCoef hSmall hf hA hO hGrad hEq.
pose V := @metric_open_ball R T b r'.
pose last := rcons s i.
pose tau := r' - r.
have hVB : V `<=` B b r' by move=> x hx; exact: ltW hx.
have hBV : B b r `<=` V by move=> x hx; exact: le_lt_trans hx hrr'.
have hVU : V `<=` U.
  move=> x hx.
  exact (@hBU x (@hVB x hx)).
have hV x : V x -> norm_domain_interior NX V x by exact: elliptic_euclidean_ball_interior.
have hfV := norm_class_open_restriction hVU hV hf.
have hLast : size last = (size s).+1 by rewrite /last size_rcons.
have hSize t : (size t <= (size s).+1)%N -> norm_class GX GY U (part U f t) 1.
  move=> ht; apply: regularity_partial_seq_class.
  by apply: norm_class_lower hf; rewrite addn1 ltnS.
have hfLast : norm_class GX GY U f (size last).+1 by rewrite hLast.
have hALast sigma xi : norm_class GX GS U
    (fun z => (A z [tuple sigma; xi] : R^o)) (size last) by rewrite hLast.
have hOLast : norm_class GX GH U Om (size last) by rewrite hLast.
have hEqU := @mk2_6_21_homogeneous_equations_finite R m k U A f Om hU last
  hfLast hALast hOLast hEq.
have hLastOrder : (size last <= (size s).+1)%N by rewrite hLast.
have hClassU := hSize last hLastOrder.
have hEqV := regularity_weak_equation_restrict hVU hV hU hClassU hEqU.
have hOmega : norm_class GX GH U (flux U A f Om last) 0%N.
  by apply: (@mk2_6_20_flux_class R m k U A f Om hU last 0); rewrite addn0.
have hOmegaV : norm_class_zero NX NH V (flux U A f Om last).
  apply/(norm_class_zeroP GX GH); exact: norm_class_open_restriction hVU hV hOmega.
have hPartial t : (size t <= (size s).+1)%N -> forall x, V x -> part U f t x = part V f t x.
  move=> ht x hx; symmetry.
  have hf' := norm_class_lower (leq_trans ht (leqnSn _)) hf.
  exact (@mk2_coordinate_partial_restrict R m Y _ hY U V hVU hV f t x hf' hx).
have hDiff t : (size t <= (size s).+1)%N -> forall x, V x ->
    D V (part V f t) x = D U (part U f t) x.
  move=> ht x hx.
  have hg := hSize t ht.
  rewrite (regularity_differential_agree_value
    (norm_class_open_restriction hVU hV hg) (hPartial t ht) hx).
  exact: current_map_differential_open_subset hg hVU (@hV x hx).
have hEqLocal : regularity_weak_equation V A (flux U A f Om last) (part V f last).
  apply: regularity_weak_equation_agree (norm_class_open_restriction hVU hV hClassU) hEqV.
  by apply: hPartial; rewrite hLast.
have hAtLast := hDiff last hLastOrder.
have hAtPrev := hDiff s (leqnSn _).
have hLocal : (holder_constant V (D V (part V f last) : T -> TH) delta < +oo)%E.
  rewrite (holder_constant_agree delta hAtLast).
  have hLe := @holder_constant_subset R T H _ hH V (B b r')
    (D U (part U f last)) delta hVB.
  exact: (le_lt_trans hLe hGrad).
have hStep := hInterior A (flux U A f Om last) f s i b r r' h hr hrr' hW hCoef hSmall hfV hLocal hOmegaV hEqLocal.
have hNormEq : scaled (D V (part V f last)) (B b r) tau delta =
    scaled (D U (part U f last)) (B b r) tau delta.
  apply: (@ho_scaled_norm_agree R T H _ hH NH)=> x hx.
  exact (@hAtLast x (@hBV x hx)).
change (is_true ((tau%:E * scaled (D V (part V f last)) (B b r) tau delta <=
  Gamma%:E * (ereal_sup [set (NH (D V (part V f s) x))%:E | x in V] +
    tau%:E * scaled (flux U A f Om last) (B b r') tau delta))%E)) in hStep.
rewrite hNormEq in hStep.
have hPrev : (ereal_sup [set (NH (D V (part V f s) x))%:E | x in V] <=
    scaled (D U (part U f s)) (B b r') tau delta)%E.
  apply/ereal_supP=> _ [x hx <-].
  rewrite (@hAtPrev x hx).
  exact (@ho_scaled_norm_ge_value R T TH NH (D U (part U f s)) (B b r') tau delta x (@hVB x hx)).
apply: le_trans hStep _.
apply: lee_wpmul2l; first by rewrite lee_fin; exact: ltW.
exact: leeD hPrev (lexx _).
Qed.
End LinearTowerInterior.
