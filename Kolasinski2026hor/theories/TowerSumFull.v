(** MK2, Lemma 6.27(g), p. 27. Sum the full higher differentials with the outer radius as weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanHomOperator FiniteCoordinates OperatorNormUP
  InnerNorm InnerMetric InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormDifferentialUP
  ContinuousMultilinearSealed ContinuousMultilinearUP ContinuousMultilinearNorm
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityOmegaClasses RegularityJetBounds
  HolderConstant RealPower HoStatement HoScaledNormLaws HoScaledNormProduct HoJetPartials
  CoveringFamilyUP MetricClosedBalls.
From MK2 Require Import TowerRadii TowerFullDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullDerivative.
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
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation JM j := (real_norm_metric_space (continuous_multilinear_norm_is_norm GY (hZ j))).
Local Notation partial U f s := (regularity_partial hY U f s).

Local Notation B := (@metric_closed_ball R T).
Local Notation grad U f s := (D (U%classic) (partial U f s)).
Local Notation scaled := (@ho_scaled_norm R T TH NH).
Local Notation jet U f j K t delta :=
  (@ho_scaled_norm R T (JM j) (ZN j) (regularity_jet hY U f j) K t delta).

(** The source sums the derivatives from order 1 through q.
    The norm comparison uses Federer's finite-coordinate bound. Its
    dimension factor is absorbed into the constant in Lemma 6.27(g). *)
Theorem mk2_6_27_tower_sum_full (U : set X) (f : X -> Y) (b : T)
    (r rho delta : R) (q : nat) (G : nat -> R) :
  (0 < m)%N -> 0 < r -> r < rho -> 0 < delta -> delta <= 1 ->
  @metric_open_ball R T b rho `<=` U -> norm_class GX GY U f q -> (forall j, 0 <= G j) ->
  let tau := (rho-r) / q.+1%:R in
  let radius p := rho - p.+1%:R * tau in
  (forall w, (size w < q)%N ->
    (scaled (grad U f w) (B b (radius (size w))) tau delta <= (G (size w).+1)%:E)%E) ->
  ((\sum_(p < q) (rho ^+ (val p))%:E * jet U f p.+1 (B b r) rho delta) <=
    ((((m%:R : R) ^+ q)^+2 * (rho/tau)^+q) *
      \sum_(p < q) tau ^+ (val p) * G (val p).+1)%R%:E)%E.
Proof.
move=> hm hr hrr hd hd1 hBU hf hG0 tau radius hGrad.
have [ht [htr [_ [hRad [_ _]]]]] := @mk2_6_27_tower_gap_laws R rho r q hr hrr.
have hBr b' : B b r b' -> U b'.
  move=> hb; apply: hBU; exact: le_lt_trans hb hrr.
have hCenter : B b r b by rewrite /metric_closed_ball /= mdistxx ltW.
have hm1 : (1 : R) <= m%:R by rewrite ler1n; exact: hm.
rewrite mulr_sumr -sumEFin.
apply: lee_sum=> p _.
have hpq : (p < q)%N := ltn_ord p.
have hq : (p.+1 <= q)%N := hpq.
have hClass := norm_class_lower hq hf.
have hNas w : size w = val p -> (scaled (grad U f w) (B b r) tau delta <= (G p.+1)%:E)%E.
  move=> hw.
  have hwq : (size w < q)%N by rewrite hw.
  have hUp := hGrad w hwq.
  rewrite hw in hUp.
  apply: le_trans _ hUp.
  apply: (@ho_scaled_norm_le R T TH NH (grad U f w) (B b r) (B b (radius p))
    tau tau delta _ (ltW ht) (lexx _) hd).
  by move=> x hx; exact: le_trans hx (andP (hRad p (ltnW hpq))).1.
have hJet := @mk2_6_27_jet_scaled_bound R m k U f (B b r) b p tau delta (G p.+1)
  hCenter hBr ht hClass hNas.
have hPow : ((m%:R : R) ^+ p.+1) ^+ 2 <= ((m%:R : R) ^+ q) ^+ 2.
  apply: lerXn2r; rewrite ?nnegrE ?exprn_ge0 ?ler0n //.
  exact: (@ler_weXn2l R m%:R hm1 (val p).+1 q hq).
have hUpper : (jet U f p.+1 (B b r) tau delta <=
    ((((m%:R : R) ^+ q)^+2) * G p.+1)%:E)%E.
  apply: le_trans hJet _.
  rewrite lee_fin; exact: (@ler_wpM2r R (G p.+1) (hG0 p.+1) _ _ hPow).
have hNorm v : 0 <= ZN p.+1 v.
  exact: real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY (hZ p.+1)).1 _.
have hWeight := @mk2_6_27_tower_change_weight R T (JM p.+1) (ZN p.+1)
  (B b r) (regularity_jet hY U f p.+1) b tau rho delta p q hNorm hCenter ht htr hd1 hpq.
apply: le_trans hWeight _.
have hTau : (0 <= (tau ^+ (val p))%:E)%E by rewrite lee_fin exprn_ge0 // ltW.
have hRatio : (0 <= ((rho/tau)^+q)%:E)%E.
  rewrite lee_fin; apply: exprn_ge0.
  exact: divr_ge0 (le_trans (ltW ht) htr) (ltW ht).
apply: le_trans (lee_wpmul2l hRatio (lee_wpmul2l hTau hUpper)) _.
rewrite -!EFinM lee_fin.
have -> : (rho/tau)^+q * (tau ^+ (val p) * (((m%:R : R)^+q)^+2 * G p.+1)) =
    (((m%:R : R)^+q)^+2 * (rho/tau)^+q) * (tau ^+ (val p) * G p.+1) by ring.
exact: lexx.
Qed.
End FullDerivative.
