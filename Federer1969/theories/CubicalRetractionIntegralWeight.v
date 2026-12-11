(** Federer (1969), 4.2.7, printed p. 404: the function (u_m)^{-m} with
    the convention 0^{-m} = oo, where u_m is the function of 4.2.6,
    p. 403. Here u_m^{-m} takes values in [0, oo], with the value oo
    wherever u_m = 0, also for m = 0 (Federer's convention 0^{-m} = oo,
    used for m - 1 = 0 in 4.2.9, p. 406). Proved: nonnegativity, the
    description of the sets {q < u_m^{-m}} by the alternative u_m = 0 or
    q u_m^m < 1, measurability of u_m^{-m} o phi for continuous phi and
    measures for which open sets are measurable, invariance under the
    group Xi of 4.2.6 (in particular under the translations tau_z, z in
    Z^n_n), and the value x_(m+1)^{-m} on the chamber B. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm FiniteCoordinates RealMetricBackground
  ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP MeasurableExtendedRationalRays
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionCentral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [unit_power_lipschitz]: |a^m - b^m| <= m |a - b| for
    a, b in [0, 1], supporting the measurability of u_m^{-m}, Federer
    4.2.7, p. 404. *)
Lemma unit_power_lipschitz (R : realType) (a b : R) m :
  0 <= a <= 1 -> 0 <= b <= 1 -> `|a ^+ m - b ^+ m| <= m%:R * `|a - b|.
Proof.
move=> /andP [ha0 ha1] /andP [hb0 hb1]; elim: m=> [|m ih].
  by rewrite !expr0 subrr normr0 mul0r.
have e : a ^+ m.+1 - b ^+ m.+1 = a * (a ^+ m - b ^+ m) + (a - b) * b ^+ m.
  by rewrite !exprS; ring.
rewrite e; apply: (le_trans (ler_normD _ _)); rewrite !normrM.
rewrite mulrSr mulrDl mul1r; apply: lerD.
  apply: (@le_trans _ _ (1 * `|a ^+ m - b ^+ m|)); last by rewrite mul1r.
  by apply: ler_wpM2r=> //; rewrite ger0_norm.
apply: (@le_trans _ _ (`|a - b| * 1)); last by rewrite mulr1.
by apply: ler_wpM2l=> //; rewrite ger0_norm ?exprn_ge0 // exprn_ile1.
Qed.

(** Source for [metric_lipschitz_sublevel_open]: {x : g(x) < c} is open
    for a Lipschitzian real function g on a metric space, Federer 2.2.7,
    p. 64, supporting 4.2.7, p. 404. *)
Lemma metric_lipschitz_sublevel_open (R : realType) (T : metricType R)
    (g : T -> R) (L c : R) : 0 <= L ->
  (forall x y, `|g x - g y| <= L * mdist x y) -> open [set x | g x < c].
Proof.
move=> hL hg; rewrite openE=> x hx.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
have hpos : 0 < 1 + L by rewrite ltr_pwDl.
have hd : 0 < (c - g x) / (1 + L) by rewrite divr_gt0 // subr_gt0.
exists ((c - g x) / (1 + L))=> // y hy /=.
have h1 : g y - g x <= L * mdist x y.
  by rewrite (le_trans (ler_norm _)) // distrC -[mdist x y]/(mdist x y) hg.
have h2 : L * mdist x y <= (1 + L) * mdist x y.
  by apply: ler_wpM2r; [exact: mdist_ge0|rewrite lerDr].
have h3 : (1 + L) * mdist x y < c - g x.
  by rewrite mulrC -ltr_pdivlMr.
have h4 : g y - g x < c - g x.
  by apply: (le_lt_trans h1); apply: (le_lt_trans h2).
by rewrite ltrD2r in h4.
Qed.

Section CubicalWeightPower.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation En := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation B := (@cubical_chamber R n).
Local Notation Xi := (@cubical_symmetry_group R n).

(** Source for [cubical_weight_power]: the function u_m^{-m} of Federer
    4.2.7, p. 404, with values in [0, oo] and 0^{-m} = oo. *)
Definition cubical_weight_power m (x : X) : extended_real_line R :=
  if u m x == 0 then +oo%E else ((u m x) ^- m)%:E.

Local Notation f := cubical_weight_power.

(** Source for [cubical_weight_power_ge0]: u_m^{-m} >= 0, because
    0 <= u_m <= 1 (4.2.6, p. 403); supporting Federer 4.2.7, p. 404. *)
Lemma cubical_weight_power_ge0 m x : (0 <= f m x)%E.
Proof.
rewrite /f; case: ifP=> _; first exact: leey.
rewrite lee_fin invr_ge0 exprn_ge0 //.
by have /andP [] := federer_4_2_6_weight_bounds m x.
Qed.

(** Source for [cubical_weight_power_level]: q < u_m(x)^{-m} if and only
    if u_m(x) = 0 or q u_m(x)^m < 1, for q >= 0, Federer 4.2.7,
    p. 404. *)
Lemma cubical_weight_power_level m x (q : R) : 0 <= q ->
  (q%:E < f m x)%E <-> u m x = 0 \/ q * u m x ^+ m < 1.
Proof.
move=> hq; have /andP [hu0 _] := federer_4_2_6_weight_bounds m x.
rewrite /f; case: eqP=> [->|hne].
  by split=> _; [left|exact: ltry].
have hp : 0 < u m x ^+ m.
  by rewrite exprn_gt0 // lt_def hu0 andbT; apply/eqP.
rewrite lte_fin -[(u m x ^+ m)^-1]mul1r ltr_pdivlMr //.
by split=> [h|[/hne []|//]]; right.
Qed.

(** Source for [cubical_weight_power_measurable]: u_m^{-m} o phi is
    measurable whenever phi is continuous and open sets are measurable,
    by 2.3.2(2), p. 73, supporting Federer 4.2.7, p. 404. *)
Lemma cubical_weight_power_measurable (T : topologicalType)
    (mu : set T -> \bar R) (hm : is_measure mu) (phi : T -> En) m :
  (forall U, open U -> measure_measurable mu U) -> continuous phi ->
  is_measure_measurable_function mu
    (partial_function_total (fun t => f m (phi t))).
Proof.
move=> hopen hphi.
have hd : measure_almost_everywhere mu
    (partial_function_domain (partial_function_total (fun t => f m (phi t)))).
  rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true.
apply/(measurable_extended_rational_upper_rays_iff hm hd)=> q.
rewrite partial_function_total_preimage.
have [hq|hq] := ltrP (ratr q : R) 0.
  have -> : (fun t => f m (phi t)) @^-1` [set y | ((ratr q : R)%:E < y)%E]
      = setT.
    apply/seteqP; split=> // t _ /=.
    exact: (lt_le_trans _ (cubical_weight_power_ge0 m (phi t))).
  exact: measure_measurable_whole.
have -> : (fun t => f m (phi t)) @^-1` [set y | ((ratr q : R)%:E < y)%E] =
    ~` (phi @^-1` [set x | - u m x < 0]) `|`
    phi @^-1` [set x | ratr q * u m x ^+ m < 1].
  apply/seteqP; split=> t /=; rewrite cubical_weight_power_level //;
    have /andP [h0 _] := federer_4_2_6_weight_bounds m (phi t).
    by case=> [->|h]; [left; rewrite oppr0 ltxx|right].
  by case=> [h|h]; [left; lra|right].
apply: (measure_measurable_union hm).
  apply: measure_measurable_complement; apply: hopen.
  apply: (proj1 (continuousP phi) hphi).
  apply: (@metric_lipschitz_sublevel_open R En _ 1)=> // x y.
  rewrite mul1r inner_metric_distanceE opprK addrC distrC.
  exact: federer_4_2_6_weight_lipschitz.
apply: hopen; apply: (proj1 (continuousP phi) hphi).
apply: (@metric_lipschitz_sublevel_open R En _ (ratr q * m%:R)).
  exact: mulr_ge0.
move=> x y; rewrite -mulrBr normrM (ger0_norm hq).
rewrite -[ratr q * m%:R * _]mulrA.
apply: ler_wpM2l=> //.
rewrite inner_metric_distanceE.
apply: (le_trans (unit_power_lipschitz _ (federer_4_2_6_weight_bounds m x)
  (federer_4_2_6_weight_bounds m y))).
by apply: ler_wpM2l=> //; exact: federer_4_2_6_weight_lipschitz.
Qed.

(** Source for [cubical_weight_power_symmetry]: u_m^{-m} o xi =
    u_m^{-m} for xi in Xi, Federer 4.2.6, p. 403, as used in 4.2.7,
    p. 405 ("u_m o tau_z = u_m for z in Z^n_n"). *)
Lemma cubical_weight_power_symmetry m xi x : (m <= n)%N -> Xi xi ->
  f m (xi x) = f m x.
Proof. by move=> hm [_ _ hu _]; rewrite /f hu. Qed.

(** Source for [cubical_weight_power_chamber]: u_m(x)^{-m} =
    x_(m+1)^{-m} for x in B, Federer 4.2.6, p. 404, and 4.2.7, p. 405;
    here k is the index m with 0-based coordinates. *)
Lemma cubical_weight_power_chamber (k : 'I_n) x : B x ->
  f k x = if x k == 0 then +oo%E else ((x k) ^- k)%:E.
Proof. by move=> hx; rewrite /f federer_4_2_6_weight_chamber. Qed.

End CubicalWeightPower.
