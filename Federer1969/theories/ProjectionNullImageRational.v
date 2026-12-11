(** Federer (1969), 4.2.11, printed pp. 408–409: the final step of the
    proof, "since psi is locally Lipschitzian, H^m[f(E cap dmn f)] = 0".
    Here the directions of the (n-m)-planes containing the centre are
    parametrised by the chart v |-> g(v) = (2v,|v|^2-1) of
    ProjectionNullImageChart.v. The map psi(v) = g(v)/(a . g(v)) is
    Lipschitzian on a small ball around each point where a . g(v) <> 0.
    A countable open base gives H^m[psi(N cap {a . g <> 0})] = 0
    whenever L^m(N) = 0, by 2.10.11 and 2.10.35. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module ring lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric InnerNormedTopology LipschitzUP MeasureUP MeasureBasic
  MeasureAlmostBasic CoveringFamilyUP MetricClosedBalls HausdorffMeasure
  HausdorffRestrictedLipschitz EuclideanHausdorffLebesgue
  EuclideanLebesgueHaar EuclideanLebesgueDimensions CountableOpenBaseUP
  CountableLocallyNullImage ProjectionNullImageChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RationalChart.
Variable R : realType.
Variable m : nat.
Local Notation V := (R_n R m).
Local Notation W := (R_n R m.+1).
Local Notation VT := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation WT := (inner_metric_space (@euclidean_inner_productP R m.+1)).
Local Notation dotV := (@euclidean_inner_product R m).
Local Notation dotW := (@euclidean_inner_product R m.+1).
Local Notation g := (@chart_generator R m).

Lemma rational_normV_sqr (v : VT) : `|v| ^+ 2 = dotV v v.
Proof. by rewrite inner_norm_topologyE inner_norm_sqr. Qed.

Lemma rational_normW_sqr (w : WT) : `|w| ^+ 2 = dotW w w.
Proof. by rewrite inner_norm_topologyE inner_norm_sqr. Qed.

Lemma rational_generator_dot (v : V) :
  dotW (g v) (g v) = (1 + dotV v v) ^+ 2.
Proof.
rewrite {1}/euclidean_inner_product chart_sum_split !ffunE chart_unlift_max.
have -> : \sum_(j < m) g v (lift ord_max j) * g v (lift ord_max j) =
    4 * dotV v v.
  rewrite /euclidean_inner_product mulr_sumr; apply: eq_bigr=> j _.
  by rewrite !ffunE chart_unlift_lift; ring.
ring.
Qed.

(** Source for [rational_generator_norm]: |g(v)| = 1+|v|^2,
    supporting Federer 4.2.11, p. 409. *)
Lemma rational_generator_norm (v : VT) : `|(g v : WT)| = 1 + `|v| ^+ 2.
Proof.
rewrite inner_norm_topologyE; apply: inner_norm_value.
  by rewrite addr_ge0 // sqr_ge0.
by rewrite rational_normV_sqr rational_generator_dot.
Qed.

Lemma rational_generator_diff_dot (v w : V) :
  dotW (g v - g w) (g v - g w) =
    4 * dotV (v - w) (v - w) + (dotV v v - dotV w w) ^+ 2.
Proof.
rewrite {1}/euclidean_inner_product chart_sum_split !ffunE chart_unlift_max.
have -> : \sum_(j < m) (g v - g w) (lift ord_max j) *
    (g v - g w) (lift ord_max j) = 4 * dotV (v - w) (v - w).
  rewrite /euclidean_inner_product mulr_sumr; apply: eq_bigr=> j _.
  by rewrite !ffunE chart_unlift_lift; ring.
ring.
Qed.

(** Source for [rational_generator_lipschitz]:
    |g(v) - g(w)| <= (2+|v|+|w|)|v-w|, supporting Federer 4.2.11,
    p. 409. *)
Lemma rational_generator_lipschitz (v w : VT) :
  `|(g v : WT) - g w| <= (2 + `|v| + `|w|) * `|v - w|.
Proof.
have hd : 0 <= `|v - w| by [].
have hs : 0 <= (2 + `|v| + `|w|) * `|v - w| by rewrite mulr_ge0 // !addr_ge0.
rewrite -(@ler_pXn2r _ 2) ?nnegrE //.
rewrite rational_normW_sqr rational_generator_diff_dot.
rewrite -!rational_normV_sqr.
set a := `|v|; set b := `|w|; set d := `|v - w|.
have ha : 0 <= a by exact: normr_ge0. have hb : 0 <= b by exact: normr_ge0.
have hab : `|a - b| <= d by rewrite /a /b /d; exact: ler_dist_dist.
have hab2 : (a - b) ^+ 2 <= d ^+ 2.
  by rewrite -real_normK ?num_real // lerXn2r ?nnegrE.
have he : (a ^+ 2 - b ^+ 2) ^+ 2 = (a - b) ^+ 2 * (a + b) ^+ 2 by ring.
rewrite he.
have h1 : (a - b) ^+ 2 * (a + b) ^+ 2 <= d ^+ 2 * (a + b) ^+ 2.
  by rewrite ler_wpM2r // sqr_ge0.
apply: (le_trans (lerD (lexx _) h1)).
have he2 : ((2 + a + b) * d) ^+ 2 =
    4 * d ^+ 2 + d ^+ 2 * (a + b) ^+ 2 + 4 * (a + b) * d ^+ 2 by ring.
rewrite he2 lerDl mulr_ge0 // ?sqr_ge0 //.
by rewrite mulr_ge0 // addr_ge0.
Qed.

(** Source for [rational_quotient_bound]: the quotient estimate
    |g1/h1 - g2/h2| <= |g1-g2|/c + |g2||h1-h2|/c^2 for |h1|,|h2| >= c,
    supporting "psi is locally Lipschitzian", Federer 4.2.11, p. 409. *)
Lemma rational_quotient_bound (g1 g2 : WT) (h1 h2 c : R) :
  0 < c -> c <= `|h1| -> c <= `|h2| ->
  `|h1^-1 *: g1 - h2^-1 *: g2| <=
    `|g1 - g2| / c + `|g2| * `|h1 - h2| / c ^+ 2.
Proof.
move=> hc hc1 hc2.
have h10 : h1 != 0 by rewrite -normr_gt0 (lt_le_trans hc hc1).
have h20 : h2 != 0 by rewrite -normr_gt0 (lt_le_trans hc hc2).
have he : h1^-1 *: g1 - h2^-1 *: g2 =
    h1^-1 *: (g1 - g2) + ((h2 - h1) / (h1 * h2)) *: g2.
  rewrite scalerBr -addrA -!scaleNr -scalerDl; congr (_ + _ *: _).
  rewrite mulrBl invfM mulrCA mulfV // mulr1 mulrA mulfV // mul1r.
  by rewrite addrA addNr add0r.
rewrite he; apply: (le_trans (ler_normD _ _)).
rewrite !normrZ; apply: lerD.
  rewrite normfV mulrC ler_wpM2l //.
  by rewrite lef_pV2 ?posrE // (lt_le_trans hc hc1).
rewrite normfV normrM distrC mulrC mulrA ler_wpM2l ?mulr_ge0 //.
rewrite expr2 lef_pV2 ?posrE ?mulr_gt0 ?normr_gt0 //.
by rewrite ler_pM // ltW.
Qed.

(** Source for [rational_chart_map]: psi(v) = g(v)/(a . g(v)),
    supporting Federer 4.2.11, p. 409. *)
Definition rational_chart_map (a : W) (v : VT) : WT :=
  (dotW a (g v))^-1 *: g v.

(** Source for [rational_chart_local_lipschitz]: psi is Lipschitzian
    on a ball around each point v0 with a . g(v0) <> 0, supporting
    "psi is locally Lipschitzian", Federer 4.2.11, p. 409. *)
Lemma rational_chart_local_lipschitz (a : W) (v0 : VT) :
  dotW a (g v0) != 0 -> exists r, 0 < r /\ exists L,
    is_metric_lipschitz_bound (metric_open_ball v0 r)
      (rational_chart_map a) L.
Proof.
move=> h0.
pose c := `|dotW a (g v0)| / 2.
have hc : 0 < c by rewrite divr_gt0 // normr_gt0.
pose rho := `|v0| + 1.
pose A := `|(a : WT)|.
have hA : 0 <= A by exact: normr_ge0.
have hv0 : 0 <= `|v0| by exact: normr_ge0.
have hrho : 0 < rho by rewrite /rho; lra.
pose Lg := 2 + rho + rho.
have hLg : 0 < Lg by rewrite /Lg; lra.
have hALg : 0 < A * Lg + 1 by have := mulr_ge0 hA (ltW hLg); lra.
pose r := Order.min 1 (c / (A * Lg + 1)).
have hr : 0 < r by rewrite lt_min ltr01 divr_gt0.
have hr1 : r <= 1 by rewrite ge_min lexx.
have hball v : metric_open_ball v0 r v -> `|v| <= rho.
  rewrite /metric_open_ball /= inner_metric_normE=> hv.
  have -> : v = v0 + (v - v0) by rewrite addrC subrK.
  apply: (le_trans (ler_normD _ _)); rewrite lerD2l.
  exact: (le_trans (ltW hv) hr1).
have hdot (v w : VT) : `|dotW a (g v) - dotW a (g w)| <=
    A * ((2 + `|v| + `|w|) * `|v - w|).
  have -> : dotW a (g v) - dotW a (g w) = dotW a ((g v : WT) - g w).
    by rewrite chart_dotBr.
  apply: (le_trans (inner_cauchy (@euclidean_inner_productP R m.+1) _ _)).
  rewrite -!inner_norm_topologyE ler_wpM2l //.
  exact: rational_generator_lipschitz.
have hlow v : metric_open_ball v0 r v -> c <= `|dotW a (g v)|.
  move=> hv.
  have hv' : `|v - v0| < r by move: hv; rewrite /metric_open_ball /=
    inner_metric_normE.
  have hd := hdot v v0.
  have hle : A * ((2 + `|v| + `|v0|) * `|v - v0|) <= c.
    have hvr := hball v hv.
    have h1 : 2 + `|v| + `|v0| <= Lg by rewrite /Lg; move: hvr; rewrite /rho;
      lra.
    have h3 : (2 + `|v| + `|v0|) * `|v - v0| <= Lg * r.
      by apply: ler_pM; rewrite ?addr_ge0 ?normr_ge0 // ltW.
    apply: (le_trans (ler_wpM2l hA h3)).
    have h5 : r <= c / (A * Lg + 1) by rewrite ge_min lexx orbT.
    apply: (@le_trans _ _ ((A * Lg + 1) * r)).
      by rewrite mulrA mulrDl mul1r lerDl ltW.
    apply: (le_trans (ler_wpM2l (ltW hALg) h5)).
    by rewrite mulrC -mulrA mulVf ?mulr1 // gt_eqF.
  have htri : `|dotW a (g v0)| <= `|dotW a (g v)| +
      `|dotW a (g v) - dotW a (g v0)|.
    rewrite -[X in `|X| <= _](subrK (dotW a (g v)) (dotW a (g v0))).
    by rewrite addrC distrC ler_normD.
  have h2c : `|dotW a (g v0)| = c + c by rewrite /c -splitr.
  move: htri; rewrite h2c=> htri.
  have := le_trans htri (lerD (lexx _) (le_trans hd hle)).
  by rewrite lerD2r.
exists r; split=> //.
pose L := Lg / c + (1 + rho ^+ 2) * (A * Lg) / c ^+ 2.
exists L; split.
  apply: addr_ge0; first exact: divr_ge0 (ltW hLg) (ltW hc).
  apply: divr_ge0; last exact: sqr_ge0.
  apply: mulr_ge0; first by have := sqr_ge0 rho; lra.
  exact: mulr_ge0 hA (ltW hLg).
move=> v w hv hw.
rewrite inner_metric_normE /rational_chart_map.
have hlv := hlow v hv; have hlw := hlow w hw.
apply: (le_trans (rational_quotient_bound (g w) (g v) hc hlw hlv)).
have hgv : `|(g v : WT) - g w| <= Lg * `|v - w|.
  apply: (le_trans (rational_generator_lipschitz v w)).
  apply: ler_wpM2r; first exact: normr_ge0.
  by have := hball v hv; have := hball w hw; rewrite /Lg; lra.
have hnv : `|(g v : WT)| <= 1 + rho ^+ 2.
  rewrite rational_generator_norm lerD2l lerXn2r ?nnegrE ?normr_ge0
    ?(ltW hrho) //.
  exact: hball.
have hdv : `|dotW a (g w) - dotW a (g v)| <= A * Lg * `|v - w|.
  rewrite distrC -mulrA; apply: (le_trans (hdot v w)).
  rewrite ler_wpM2l // ler_wpM2r ?normr_ge0 //.
  by have := hball v hv; have := hball w hw; rewrite /Lg; lra.
rewrite inner_metric_normE (distrC w v) /L mulrDl.
apply: lerD.
  rewrite mulrAC; apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  by rewrite [X in X <= _]distrC.
rewrite [X in _ <= X]mulrAC; apply: ler_wpM2r; first by rewrite invr_ge0
  sqr_ge0.
rewrite -mulrA; apply: ler_pM=> //; exact: normr_ge0.
Qed.

(** Source for [rational_chart_null_image]: psi maps L^m null sets
    of {v : a . g(v) <> 0} onto H^m null sets, the final step of
    Federer 4.2.11, p. 409, by 2.10.11 and 2.10.35. *)
Theorem rational_chart_null_image (a : W) (N : set VT) :
  euclidean_lebesgue_measure m N = 0%E ->
  @hausdorff_measure R WT m
    (rational_chart_map a @` (N `&` [set v | dotW a (g v) != 0])) = 0%E.
Proof.
move=> hN.
have [U hU] := @euclidean_countable_open_base R m.
apply: (countable_locally_null_image (@hausdorff_measure_is_measure R WT m) hU).
move=> v0 [hv0N hv0].
have [r [hr [L hL]]] := rational_chart_local_lipschitz hv0.
exists (metric_open_ball v0 r); split; first exact: metric_open_ball_open.
split; first by rewrite /metric_open_ball /= inner_metric_normE subrr normr0.
have hsub : (N `&` [set v | dotW a (g v) != 0]) `&` metric_open_ball v0 r
    `<=` metric_open_ball v0 r by move=> v [].
have hle := hausdorff_lipschitz_on_bound m hL hsub.
have hHN : @hausdorff_measure R VT m
    ((N `&` [set v | dotW a (g v) != 0]) `&` metric_open_ball v0 r) = 0%E.
  apply: (measure_null_subset (@hausdorff_measure_is_measure R VT m)
    (B := N)); first by move=> v [[]].
  by rewrite (euclidean_hausdorff_spherical_lebesgue N).1.
rewrite hHN mule0 in hle.
apply/eqP; rewrite eq_le hle.
exact: (measure_nonnegative (@hausdorff_measure_is_measure R WT m)).
Qed.

End RationalChart.
