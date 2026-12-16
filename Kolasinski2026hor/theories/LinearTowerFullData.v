(** MK2, Lemma 6.27, pp. 25–27. Obtain the bounds for the
    coordinate equations from the norms of the full derivatives. *)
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
From Federer Require Import HoJetPartials EllipticEnergyComparison HoTheoremBase
  RegularityHolderTwoLocal HoStepEstimate.
From MK2 Require Import LegendreSet FluxRecursion CoefficientPartials LinearTowerEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearTowerFullData.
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
Local Notation scaled := (@ho_scaled_norm R T TH NH).

Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX (inner_norm hY) GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX (inner_norm hY) GX GY).
Local Notation JM j := (real_norm_metric_space (continuous_multilinear_norm_is_norm GY (hZ j))).
Local Notation jet U f j K t delta :=
  (@ho_scaled_norm R T (JM j) (ZN j) (regularity_jet hY U f j) K t delta).

Local Notation slot A u v := (fun z : X => (A z [tuple u; v] : R^o)).
Local Notation NS := (inner_norm hS).
Local Notation ZNS j := (@ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation ZNH j := (@ContinuousMultilinear.norm R j X H NX NH GX GH).
Local Notation hZH j := (@ContinuousMultilinear.laws R j X H NX NH GX GH).
Local Notation JH j := (real_norm_metric_space (continuous_multilinear_norm_is_norm GH (hZH j))).
Local Notation omega_jet U Om j := (regularity_jet hH U Om j).
Local Notation coef_jet U A j u v := (regularity_jet hS U (slot A u v) j).

Local Lemma coordinate_word_witness (s : seq 'I_m) :
  exists w : {ffun 'I_(size s) -> 'I_m}, [seq w i | i <- enum 'I_(size s)] = s.
Proof.
pose t := @Tuple (size s) 'I_m s (eqxx (size s)).
exists [ffun j => tnth t j].
rewrite -[RHS](map_tnth_enum t).
by apply: eq_map=> j; rewrite ffunE.
Qed.

Theorem mk2_6_27_linear_quantitative_full_data (c M delta : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps, 0 < eps /\
  forall q, (0 < q)%N ->
  exists Gamma, 0 < Gamma /\
  forall (U : set X) (A : X -> S_m H R^o 2) (f : X -> Y) (Om : X -> H)
      (hU : forall x, U x -> norm_domain_interior NX U x),
  forall (b : T) (K0 : set T) r rho h a0 a1 O G,
    0 < r -> r < rho -> V b rho `<=` K0 -> K0 `<=` U ->
    (forall x, K0 x -> mk2_6_19_W c M (A x)) ->
    elliptic_coefficient_holder_bound K0 A delta h ->
    real_power rho delta * h <= eps ->
    @open (real_norm_metric_space GX) U ->
    (forall x, U x -> is_strongly_elliptic_form (A x)) ->
    is_holder_jet_class hY U f 1 delta ->
    (forall u v : H, is_holder_jet_class hS U (slot A u v) q.-1 delta) ->
    is_holder_jet_class hH U Om q.-1 delta ->
    regularity_weak_equation U A Om f ->
    (forall i, 0 <= a0 i) -> (forall i, 0 <= a1 i) -> (forall i, 0 <= O i) -> 0 <= G ->
    (forall i x (u v : H), (i < q)%N -> K0 x -> NH u <= 1 -> NH v <= 1 ->
      ZNS i (coef_jet U A i u v x) <= a0 i) ->
    (forall i x y (u v : H), (i < q)%N -> K0 x -> K0 y -> NH u <= 1 -> NH v <= 1 ->
      ZNS i (coef_jet U A i u v x-coef_jet U A i u v y) <= a1 i*real_power (mdist x y) delta) ->
    (forall i, (i < q)%N ->
      (@ho_scaled_norm R T (JH i) (ZNH i) (omega_jet U Om i) K0 rho delta <= (O i)%:E)%E) ->
    (scaled (@current_map_differential R m k U f) K0 rho delta <= G%:E)%E ->
    let Ac := \sum_(i < q | (0 < i)%N) rho ^+ (val i) * (a0 i + real_power rho delta * a1 i) in
    let Oc := \sum_(i < q) rho ^+ (val i) * O i in
    ((\sum_(p < q) (rho ^+ (val p))%:E * jet U f p.+1 (B b r) rho delta) <=
      (Gamma * (rho/(rho-r))^+q * (1+Ac)^+q * (G+Oc))%:E)%E.
Proof.
move=> hm hc hcM hd hd1.
have [eps [heps hOrder]] := @mk2_6_27_linear_quantitative R m k c M delta hm hc hcM hd hd1.
exists eps; split=> // q hq.
have [Gamma [hGamma hEstimate]] := hOrder q hq.
exists Gamma; split=> //.
move=> U A f Om hU b K0 r rho h a0 a1 O G hr hrr hBK hKU hW hHolder hs hOpen hStrong hF1 hA hO hEq
  ha0 ha1 hO0 hG hAnorm hAholder hLoad hInit.
have hLe p : (p < q)%N -> (p <= q.-1)%N.
  by rewrite -[q in (p < q)%N](prednK hq) ltnS.
have [dA hDA0] := @mk2_6_27_coefficient_partials R m k U A hU q.-1 (fun u v => (hA u v).1).
have hDA w x u v : (size w < q)%N -> U x ->
    elliptic_form_value (dA w x) u v = regularity_partial hS U (slot A u v) w x.
  move=> hw hx; exact: (hDA0 w x u v (hLe _ hw) hx).
have hSlotClass (w : seq 'I_m) u v : (size w < q)%N -> norm_class GX GS U (slot A u v) (size w).
  move=> hw; exact: norm_class_lower (hLe _ hw) (hA u v).1.
have hC0 w x : (size w < q)%N -> K0 x -> (opnorm (dA w x) <= (a0 (size w))%:E)%E.
  move=> hw hx; apply/symmetric_operator_norm_bound=> /tupleP [u t].
  case/tupleP: t=> v t; rewrite (tuple0 t)=> ht.
  have hu : NH u <= 1 := ht ord0.
  have hv : NH v <= 1 := ht ord_max.
  change (`|elliptic_form_value (dA w x) u v| <= a0 (size w)).
  rewrite (hDA w x u v hw (hKU x hx)).
  have [s e] := coordinate_word_witness w.
  have hp := @ho_partial_le_jet_norm R m R^o _ hS U (slot A u v) (size w) x s
    (hSlotClass w u v hw) (hKU x hx).
  rewrite e scalar_inner_normE in hp.
  exact: le_trans hp (hAnorm (size w) x u v hw hx hu hv).
have hC1 w x y : (size w < q)%N -> K0 x -> K0 y ->
    (opnorm (dA w x-dA w y)%R <= (a1 (size w)*real_power (mdist x y) delta)%:E)%E.
  move=> hw hx hy; apply/symmetric_operator_norm_bound=> /tupleP [u t].
  case/tupleP: t=> v t; rewrite (tuple0 t)=> ht.
  have hu : NH u <= 1 := ht ord0.
  have hv : NH v <= 1 := ht ord_max.
  change (`|elliptic_form_value (dA w x-dA w y)%R u v| <= a1 (size w)*real_power (mdist x y) delta).
  rewrite elliptic_form_value_sub (hDA w x u v hw (hKU x hx)) (hDA w y u v hw (hKU y hy)).
  have [s e] := coordinate_word_witness w.
  have hp := @ho_partial_difference_le_jet R m R^o _ hS U (slot A u v) (size w) x y s
    (hSlotClass w u v hw) (hKU x hx) (hKU y hy).
  rewrite e scalar_inner_normE in hp.
  exact: le_trans hp (hAholder _ x y u v hw hx hy hu hv).
have hO0w w : (size w < q)%N ->
    (scaled (regularity_partial hH U Om w) K0 rho delta <= (O (size w))%:E)%E.
  move=> hw.
  have [s e] := coordinate_word_witness w.
  have hClass := norm_class_lower (hLe _ hw) hO.1.
  have hNorm := @ho_partial_scaled_le_jet R m H _ hH U K0 Om (size w) rho delta s hClass hKU.
  rewrite e in hNorm.
  exact: le_trans hNorm (hLoad _ hw).
have hI : (scaled (grad U f [::]) K0 rho delta <= G%:E)%E.
  have hNil x : U x -> f x=regularity_partial hY U f [::] x.
    move=> hx; symmetry; exact: ho_partial_nil.
  have hGrad x : K0 x -> grad U f [::] x = @current_map_differential R m k U f x.
    move=> hx; exact: (regularity_differential_agree_value hF1.1 hNil (hKU x hx)).
  rewrite (@ho_scaled_norm_agree R T H _ hH NH (grad U f [::]) (@current_map_differential R m k U f)
    K0 rho delta hGrad).
  exact: hInit.
exact: (@hEstimate U A f Om hU b K0 r rho h dA a0 a1 O G hr hrr (fun x hx=> hKU x (hBK x hx)) hBK hW hHolder
  hs hOpen hStrong hF1 hA hO hEq hDA ha0 ha1 hO0 hG hC0 hC1 hO0w hI).
Qed.

(** In the coefficient norm the supremum also ranges over the
    two unit slots of the symmetric form. *)
Definition mk2_6_27_coefficient_jet_sup (U : set X) (A : X -> F) (K : set T) i : \bar R :=
  ereal_sup [set y | y = 0%E \/ exists (x : T) (u v : H),
    K x /\ NH u <= 1 /\ NH v <= 1 /\ y = (ZNS i (coef_jet U A i u v x))%:E].

Definition mk2_6_27_coefficient_jet_holder (U : set X) (A : X -> F) (K : set T) i delta : \bar R :=
  ereal_sup [set y | y = 0%E \/ exists (x z : T) (u v : H),
    K x /\ K z /\ NH u <= 1 /\ NH v <= 1 /\
    y = (ZNS i (coef_jet U A i u v x-coef_jet U A i u v z) / real_power (mdist x z) delta)%:E].

Local Notation coef_sup := mk2_6_27_coefficient_jet_sup.
Local Notation coef_holder := mk2_6_27_coefficient_jet_holder.
Local Notation omega_scaled U Om K i rho delta :=
  (@ho_scaled_norm R T (JH i) (ZNH i) (omega_jet U Om i) K rho delta).
Local Notation first_scaled U f K rho delta :=
  (scaled (@current_map_differential R m k U f) K rho delta).

Local Lemma scaled_norm_nonnegative_at (S : metricType R) (N : S -> R) (g : T -> S)
    (K : set T) rho delta x :
  K x -> 0 <= N (g x) -> (0 <= @ho_scaled_norm R T S N g K rho delta)%E.
Proof.
move=> hx hN; rewrite /ho_scaled_norm.
have hl : (0 <= ereal_sup [set (N (g y))%:E | y in K])%E.
  apply: le_trans (_ : (0 <= (N (g x))%:E)%E) _; first by rewrite lee_fin.
  by apply: ereal_sup_ubound; exists x.
apply: (@adde_ge0 R _ _ hl).
apply: mule_ge0; first by rewrite lee_fin; exact: real_power_nonnegative.
exact: holder_constant_nonnegative.
Qed.

Theorem mk2_6_27_linear_quantitative_norms (c M delta : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists eps, 0 < eps /\
  forall q, (0 < q)%N ->
  exists Gamma, 0 < Gamma /\
  forall (U : set X) (A : X -> F) (f : X -> Y) (Om : X -> H)
      (hU : forall x, U x -> norm_domain_interior NX U x),
  forall (b : T) (K : set T) r rho h,
    0 < r -> r < rho -> V b rho `<=` K -> K `<=` U ->
    (forall x, K x -> mk2_6_19_W c M (A x)) ->
    elliptic_coefficient_holder_bound K A delta h ->
    real_power rho delta * h <= eps ->
    @open (real_norm_metric_space GX) U ->
    (forall x, U x -> is_strongly_elliptic_form (A x)) ->
    is_holder_jet_class hY U f 1 delta ->
    (forall u v : H, is_holder_jet_class hS U (slot A u v) q.-1 delta) ->
    is_holder_jet_class hH U Om q.-1 delta ->
    regularity_weak_equation U A Om f ->
    (forall i, (i < q)%N ->
      coef_sup U A K i \is a fin_num /\ coef_holder U A K i delta \is a fin_num /\
      omega_scaled U Om K i rho delta \is a fin_num) ->
    first_scaled U f K rho delta \is a fin_num ->
    let Ac := \sum_(i < q | (0 < i)%N) rho ^+ (val i) *
      (fine (coef_sup U A K i) + real_power rho delta * fine (coef_holder U A K i delta)) in
    let Oc := \sum_(i < q) rho ^+ (val i) * fine (omega_scaled U Om K i rho delta) in
    ((\sum_(p < q) (rho ^+ (val p))%:E * jet U f p.+1 (B b r) rho delta) <=
      (Gamma * (rho/(rho-r))^+q * (1+Ac)^+q * (fine (first_scaled U f K rho delta)+Oc))%:E)%E.
Proof.
move=> hm hc hcM hd hd1.
have [eps [heps hOrder]] := @mk2_6_27_linear_quantitative_full_data c M delta hm hc hcM hd hd1.
exists eps; split=> // q hq.
have [Gamma [hGamma hEstimate]] := hOrder q hq.
exists Gamma; split=> //.
move=> U A f Om hU b K r rho h hr hrr hBK hKU hW hHolder hs hOpen hStrong hF1 hA hO hEq hFinite hInit.
pose a0 i := fine (coef_sup U A K i).
pose a1 i := fine (coef_holder U A K i delta).
pose O i := fine (omega_scaled U Om K i rho delta).
pose G := fine (first_scaled U f K rho delta).
have hKb : K b.
  apply: hBK.
  rewrite /metric_open_ball /= mdistxx.
  exact: lt_trans hr hrr.
have ha0 i : 0 <= a0 i.
  apply: fine_ge0; apply: ereal_sup_ubound; by left.
have ha1 i : 0 <= a1 i.
  apply: fine_ge0; apply: ereal_sup_ubound; by left.
have hO0 i : 0 <= O i.
  apply: fine_ge0.
  apply: (@scaled_norm_nonnegative_at (JH i) (ZNH i) (omega_jet U Om i) K rho delta b hKb).
  exact: real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GH (hZH i)).1 _.
have hG : 0 <= G.
  apply: fine_ge0.
  exact: (@scaled_norm_nonnegative_at TH NH (@current_map_differential R m k U f)
    K rho delta b hKb (inner_norm_nonnegative hH _)).
have hAnorm i x u v : (i < q)%N -> K x -> NH u <= 1 -> NH v <= 1 ->
    ZNS i (coef_jet U A i u v x) <= a0 i.
  move=> hi hx hu hv.
  have hU0 : ((ZNS i (coef_jet U A i u v x))%:E <= coef_sup U A K i)%E.
    apply: ereal_sup_ubound; right; by exists x,u,v.
  by move: hU0; rewrite -(fineK (hFinite i hi).1) lee_fin.
have hAholder i x y u v : (i < q)%N -> K x -> K y -> NH u <= 1 -> NH v <= 1 ->
    ZNS i (coef_jet U A i u v x-coef_jet U A i u v y) <= a1 i*real_power (mdist x y) delta.
  move=> hi hx hy hu hv.
  case: (eqVneq x y)=> [->|hxy].
  - rewrite subrr (real_seminorm_zero (continuous_multilinear_norm_is_norm GS
      (@ContinuousMultilinear.laws R i X R^o NX NS GX GS)).1).
    exact: mulr_ge0 (ha1 i) (real_power_nonnegative _ _).
  have hPos : 0 < real_power (mdist x y) delta.
    apply: real_power_strictly_positive; by rewrite mdist_gt0.
  rewrite -ler_pdivrMr //.
  have hU1 : ((ZNS i (coef_jet U A i u v x-coef_jet U A i u v y) /
                real_power (mdist x y) delta)%:E <= coef_holder U A K i delta)%E.
    apply: ereal_sup_ubound; right; by exists x,y,u,v.
  by move: hU1; rewrite -(fineK (hFinite i hi).2.1) lee_fin.
have hLoad i : (i < q)%N -> (omega_scaled U Om K i rho delta <= (O i)%:E)%E.
  by move=> hi; rewrite /O (fineK (hFinite i hi).2.2).
have hI : (first_scaled U f K rho delta <= G%:E)%E.
  by rewrite /G (fineK hInit).
exact: (@hEstimate U A f Om hU b K r rho h a0 a1 O G hr hrr hBK hKU hW hHolder hs hOpen hStrong hF1 hA hO hEq
  ha0 ha1 hO0 hG hAnorm hAholder hLoad hI).
Qed.
End LinearTowerFullData.
