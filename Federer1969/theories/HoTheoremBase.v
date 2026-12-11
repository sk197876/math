(** MK2.tex, thm:ho (est) for q = 2, ll. 2853–2960 (eq:ho:base-est,
    eq:ho:F2), cf. Federer (1969), 5.2.15, pp. 555–557: the estimate
    property [ho_estimate_property] at order 2.

    - [ho_sum_ffun_const], [ho_word_one], [ho_partial_nil]: counting
      words, the word of length 1, D_s f for the empty word s.
    - [ho_partial_ball_column]: on U(b, rho) the partial D_i f of f on
      U(b, rho) is D f(x) e_i, D taken on U.
    - [ho_term_one_bound]: rho^0 |D f|_(delta, B(b, rho_2), rho) <=
      2 m^2 E.
    - [ho_term_two_bound]: rho |D^2 f|_(delta, B(b, rho_2), rho) <=
      2 m^4 rho B, if every D D_i f has the scaled norm at most B on
      B(b, rho_2), from [ho_q2_estimate] (HoQ2Estimate.v).
    - [ho_estimate_two]: (est) at order 2, Gamma_2 = Delta (Lambda
      (1 + E))^9, with eps = min{eps_0, c/4} (MK2 lem:H, l. 2362). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner ScalarInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  CurrentMapDifferential SymmetricForms ContinuousMultilinearSealed
  CoveringFamilyUP MetricClosedBalls RealPower HolderConstant
  FrozenSystemStatements RegularityStatement RegularityJetPartials
  DifferenceQuotientBasics RegularityVectorWeakLimit HoStatement
  HoScaledNormLaws HoJetPartials HoQualitative HoQ2Setup HoQ2Estimate
  HoStepEstimate RegularityLinearStep RegularityHolderTwoLocal
  HoTheoremArith HoTheoremSkeleton RegularityHomColumns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoTheoremBase.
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
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation Dy := (regularity_partial hY).

(** Source for [ho_sum_ffun_const]: the number of words of length p
    in m letters is m^p. *)
Lemma ho_sum_ffun_const (p : nat) (a : R) :
  \sum_(t : {ffun 'I_p -> 'I_m}) a = (m ^ p)%:R * a.
Proof. by rewrite sumr_const card_ffun !card_ord mulr_natl. Qed.

(** Source for [ho_partial_ball_column]: Federer 3.1.11, p. 223: on
    U(b, rho) inside U, the first partial D_i f of f on U(b, rho) is
    D f(x) e_i, with D taken on U. *)
Lemma ho_partial_ball_column (U : set X) (f : X -> Y) (b : T) (rho : R)
    (i : 'I_m) (x : X) :
  norm_class GX GY U f 1 -> norm_class GX GY (Bo b rho) f 1 ->
  Bo b rho `<=` U -> Bo b rho x ->
  Dy (Bo b rho) f [:: i] x = D U f x (e i).
Proof.
move=> hU hB hsub hx.
rewrite (regularity_partial_first_euclidean (k := 1)) //.
by rewrite (current_map_differential_open_subset hU hsub
  (ho_open_ball_interior hx)).
Qed.

(** Source for [ho_partial_nil]: Federer 3.1.11, p. 223: D_s f for the
    empty sequence s is f on U. *)
Lemma ho_partial_nil (U : set X) (f : X -> Y) (x : X) :
  U x -> Dy U f [::] x = f x.
Proof. by move=> hx; apply: regularity_partial_value. Qed.

(** Source for [ho_word_one]: the word of a map 'I_1 -> 'I_m. *)
Lemma ho_word_one (t : {ffun 'I_1 -> 'I_m}) :
  [seq t l | l <- enum 'I_1] = [:: t ord0].
Proof. by rewrite enum_ordSl enum_ord0. Qed.

(** Source for [ho_term_one_bound]: MK2 thm:ho, l. 2805: the summand of
    order 1 on B(b, r), r < rho, is at most 2 m^2 E, where E bounds the
    scaled norm of D f on B(b, rho). *)
Lemma ho_term_one_bound (U : set X) (f : X -> Y) (b : T) (rho r delta E : R) :
  0 < rho -> r < rho -> norm_class GX GY U f 1 ->
  norm_class GX GY (Bo b rho) f 1 -> B b rho `<=` U ->
  (@ho_scaled_norm R T TH NH (D U f : T -> TH) (B b rho) rho delta
    <= E%:E)%E ->
  (ho_derivative_term f b rho r delta 1 <= (2 * (m ^ 2)%:R * E)%:E)%E.
Proof.
move=> hrho hr hU hB hBU hE.
have hBo : Bo b rho `<=` B b rho by move=> x hx; exact: ltW.
have hsub : Bo b rho `<=` U by move=> x hx; exact: hBU (hBo x hx).
have hK : B b r `<=` Bo b rho by move=> x hx; exact: le_lt_trans hx hr.
have hb : B b rho b by rewrite /metric_closed_ball /= mdistxx ltW.
have [hsup hhol] := ho_scaled_norm_bounds hb hrho hE.
have hP : 0 < real_power rho delta := real_power_strictly_positive delta hrho.
have hcol (i : 'I_m) x := @ho_partial_ball_column U f b rho i x hU hB hsub.
rewrite /ho_derivative_term expr0 mul1e.
apply: le_trans (ho_jet_scaled_partials (a := fun=> E)
  (beta := fun=> E / real_power rho delta) hB hK (ltW hrho) _ _) _.
- move=> t x hx; rewrite ho_word_one hcol; last exact: hK.
  apply: le_trans (regularity_hom_column_le_norm _ _) _.
  by apply: hsup; apply: hBo; exact: hK.
- move=> t; have [h0 hh] := hhol; split=> // x y hx hy.
  rewrite ho_word_one !hcol; try exact: hK.
  rewrite !inner_metric_distanceE -regularity_hom_subE.
  apply: le_trans (regularity_hom_column_le_norm _ _) _.
  by rewrite -inner_metric_distanceE; apply: hh; apply: hBo; exact: hK.
rewrite ho_sum_ffun_const lee_fin expn1.
have -> : real_power rho delta * (E / real_power rho delta) = E.
  by rewrite mulrC divfK // lt0r_neq0.
by rewrite (_ : m%:R * _ = 2 * (m ^ 2)%:R * E) // natrX; ring.
Qed.

(** Source for [ho_term_two_bound]: MK2 thm:ho, ll. 2930–2945
    (eq:ho:F2): if, for every i, D_i f = D f e_i is of class 1 on
    U(b, r_2) and D D_i f has the scaled norm at most B on B(b, r),
    then the summand of order 2 on B(b, r) is at most 2 m^4 rho B. *)
Lemma ho_term_two_bound (U : set X) (f : X -> Y) (b : T)
    (rho r r2 delta Bst : R) :
  0 < r -> r < r2 -> r2 < rho -> norm_class GX GY U f 1 ->
  norm_class GX GY (Bo b rho) f 2 -> Bo b rho `<=` U ->
  (forall i : 'I_m,
    norm_class GX GY (Bo b r2) (fun x => D U f x (e i)) 1 /\
    (@ho_scaled_norm R T TH NH
      (D (Bo b r2) (fun x => D U f x (e i)) : T -> TH) (B b r) rho delta
      <= Bst%:E)%E) ->
  (ho_derivative_term f b rho r delta 2 <=
    (2 * (m ^ 4)%:R * (rho * Bst))%:E)%E.
Proof.
move=> hr hrr2 hr2 hU hf2 hsub hD.
have hrho : 0 < rho by apply: lt_trans hr2; exact: lt_trans hrr2.
have hf1 : norm_class GX GY (Bo b rho) f 1 :=
  norm_class_lower (isT : 1 <= 2)%N hf2.
have hsub2 : Bo b r2 `<=` Bo b rho by move=> x hx; exact: lt_trans hx hr2.
have hint y : Bo b rho y -> norm_domain_interior NX (Bo b rho) y.
  exact: ho_open_ball_interior.
have hagree (i : 'I_m) x : B b r x ->
    D (Bo b r2) (Dy (Bo b rho) (Dy (Bo b rho) f [::]) [:: i]) x =
    D (Bo b r2) (fun y => D U f y (e i)) x.
  move=> hx; apply: (regularity_differential_agree_value (hD i).1);
    last exact: le_lt_trans hx hrr2.
  move=> y hy; have hy' := hsub2 y hy.
  rewrite -(@ho_partial_ball_column U f b rho i y hU hf1 hsub hy').
  by apply: regularity_partial_agree=> // z hz; rewrite ho_partial_nil.
have hJ := @ho_step_jet_estimate R m k (Bo b rho) f 0 b r r2 rho rho delta
  Bst hint hf2 hsub2 hr hrr2 hrho (ltW hrho).
have hs0 (i : 'I_m) (s : seq 'I_m) : size s = 0%N ->
    (@ho_scaled_norm R T TH NH
      (D (Bo b r2) (Dy (Bo b rho) (Dy (Bo b rho) f s) [:: i]) : T -> TH)
      (B b r) rho delta <= Bst%:E)%E.
  case: s=> [|//] _; have [_ hs] := hD i; apply: le_trans hs.
  by rewrite (ho_scaled_norm_agree _ _ _ (hagree i)).
have hJ2 := hJ hs0; rewrite /ho_derivative_term expr1.
apply: le_trans (lee_wpmul2l (x := rho%:E) _ hJ2) _.
  by rewrite lee_fin ltW.
have hP : 0 < real_power rho delta := real_power_strictly_positive delta hrho.
have -> : real_power rho delta * (Bst / real_power rho delta) = Bst.
  by rewrite mulrC divfK // lt0r_neq0.
rewrite ho_sum_ffun_const -EFinM lee_fin.
suff -> : rho * ((m ^ 2)%:R * ((m ^ 2)%:R * (Bst + Bst))) =
    2 * (m ^ 4)%:R * (rho * Bst) by [].
by rewrite !natrX; ring.
Qed.

(** Source for [ho_estimate_two]: MK2 thm:ho (est) for q = 2,
    ll. 2853–2960, cf. Federer 5.2.15, pp. 555–557. With eps =
    min{eps_0, c/4} (MK2 lem:H, l. 2362) and Pi = Lambda (1 + E), the
    sum of order 2 on B(b, rho_2) is at most
    2 m^2 E + 2 m^4 Delta_2 Pi^3 <= Delta Pi^9 = Gamma_2, where
    Delta = 2 m^2 + 2 m^4 Delta_2 and Delta_2 is given by
    [ho_q2_estimate]. *)
Theorem ho_estimate_two (c M delta eps0 Gamma0 : R) :
  federer_5_2_14_holds R m k ->
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists Delta2 : R, 0 <= Delta2 /\
    @ho_estimate_property R m k c M delta (Num.min eps0 (c / 4)) 2 Delta2.
Proof.
move=> h5214 hcon hc hcM hd0 hd1.
have [D2 [hD2 hq2]] := ho_q2_estimate hcon hc hcM hd0 hd1.
exists (2 * (m ^ 2)%:R + 2 * (m ^ 4)%:R * D2); split.
  by rewrite addr_ge0 ?mulr_ge0 ?ler0n ?ltW.
move=> V G U f A b rho Z alpha E hyp hE hsm.
have [hrho hBU] : 0 < rho /\ B b rho `<=` U.
  by case: hyp=> _ [_ [_ [_ [_ [_ [_ [_ [_ [hrho [hBU _]]]]]]]]]].
have hf : norm_class GX GY U f 1 by case: hyp=> _ [_ [_ [_ [hf _]]]].
have hf2 : norm_class GX GY (Bo b rho) f 2 :=
  (ho_conclusions_of_5_2_14 h5214 hc hd0 hd1 hyp).1.1.
have hf1 := norm_class_lower (isT : (1 <= 2)%N) hf2.
have hsub : Bo b rho `<=` U by move=> x hx; apply: hBU; exact: ltW.
have hE0 : 0 <= E.
  have [E' [hE' hE'0]] := ho_E_finite hd0 hyp.
  by move: hE'; rewrite hE=> -[->].
have hEle : (ho_E U f b rho delta <= E%:E)%E by rewrite hE.
have hr0 : 0 < ho_radius rho 2 := ho_radius_gt0 2 hrho.
have hr1 : ho_radius rho 2 < rho.
  by rewrite /ho_radius expr2; lra.
have hrr2 : ho_radius rho 2 < 13 / 16 * rho.
  by rewrite /ho_radius expr2; lra.
have hr2 : 13 / 16 * rho < rho by lra.
have h1 := ho_term_one_bound hrho hr1 hf hf1 hBU hEle.
have h2 := @ho_term_two_bound U f b rho (ho_radius rho 2) (13 / 16 * rho)
  delta (D2 * (ho_lambda rho alpha 2 * (1 + E)) ^+ 3 / rho)
  hr0 hrr2 hr2 hf hf2 hsub (fun i => hq2 2%N V G U f A b rho Z alpha i E
    hyp hsm hE).
rewrite !ho_derivative_sum_recr {1}/ho_derivative_sum big_geq // add0e.
apply: le_trans (leeD h1 h2) _.
rewrite -EFinD lee_fin (ho_gamma_step _ _ _ 0).
rewrite (_ : ho_gamma _ _ E 1 = E) // (_ : (3 ^ 2)%N = 9) //.
have -> : rho * (D2 * (ho_lambda rho alpha 2 * (1 + E)) ^+ 3 / rho) =
    D2 * (ho_lambda rho alpha 2 * (1 + E)) ^+ 3.
  by rewrite mulrC divfK // lt0r_neq0.
set Pi := ho_lambda rho alpha 2 * (1 + E).
have hPi1 : 1 <= Pi.
  apply: (@le_trans _ _ (1 * 1)); first by rewrite mul1r.
  by apply: ler_pM; rewrite ?ler01 ?ho_lambda_ge1 ?lerDl.
have hEPi : E <= Pi.
  apply: (@le_trans _ _ (1 * (1 + E))); first by rewrite mul1r lerDr.
  by apply: ler_pM; rewrite ?ler01 ?ho_lambda_ge1 ?addr_ge0.
rewrite [(_ + _) * _]mulrDl; apply: lerD.
  apply: ler_wpM2l; first by rewrite mulr_ge0.
  apply: (le_trans hEPi); rewrite -{1}[Pi]expr1.
  exact: ler_weXn2l.
rewrite -[_ * D2 * _]mulrA; apply: ler_wpM2l; first by rewrite mulr_ge0.
apply: ler_wpM2l; first exact: ltW.
exact: ler_weXn2l.
Qed.
End HoTheoremBase.
