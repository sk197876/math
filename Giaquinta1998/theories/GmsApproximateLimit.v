(** Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    Lemma 1(i), p. 232: at a Lebesgue point the map has an approximate
    limit in the sense of Federer (1969), 2.9.12, p. 158, with respect
    to Lebesgue measure and the centred closed balls of 2.8.9, p. 151, as
    in 3.1.2, p. 212. Blueprint lemma [lem:aplim] of
    [blueprint/gms_blueprint.tex]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume EuclideanNoncenteredVitali
  MetricClosedBalls MetricDiameter MetricDiameterUP CenteredBallRelations
  CoveringRelationFineness CoveringFiniteLimitBounds PartialFunctionUP
  PartialFunctionBasic MeasureUP MeasureBasic MeasureRestriction
  MeasureDerivates MeasureSetDensity MeasureApproximateLimitUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Giaquinta1998 Require Import GmsLebesguePoint GmsBallNorms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateLimit.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation MT := [the metricType R of T].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).

(** Source for [gms_closed_ball_diameter_lower]: in [R^n] with
    [0 < n] the closed ball [B(x,r)] contains a point at distance [r]
    from [x], so its diameter in the sense of Federer (1969), 2.10.2,
    p. 171, is at least [r]; auxiliary for blueprint lemma [lem:aplim]. *)
Lemma gms_closed_ball_diameter_lower (x : T) (r : R) :
  (0 < n)%N -> 0 <= r ->
  (r%:E <= extended_metric_diameter (metric_closed_ball (x : MT) r))%E.
Proof.
move=> hn hr.
pose v : X := [ffun _ => 1].
have hv : NX v != 0.
  rewrite inner_norm_eq0; apply/eqP=> hv0.
  have := congr1 (fun w : X => w (Ordinal hn)) hv0.
  by rewrite /v !ffunE => /eqP; rewrite oner_eq0.
have hvp : 0 < NX v by rewrite lt_def hv inner_norm_nonnegative.
pose z : T := x + (r / NX v) *: v.
have hz : mdist (x : MT) z = r.
  rewrite inner_metric_distanceE /z opprD addrA subrr add0r inner_normN.
  rewrite inner_normZ ger0_norm ?divfK //.
  exact: divr_ge0 hr (ltW hvp).
have hS :=
  extended_metric_diameter_specification (metric_closed_ball (x : MT) r).
have hx : metric_closed_ball (x : MT) r x.
  by rewrite /metric_closed_ball /= mdistxx.
have hzS : metric_closed_ball (x : MT) r z by rewrite /metric_closed_ball /= hz.
by have := metric_diameter_upper hS hx hzS; rewrite hz.
Qed.

(** Source for [gms_lebesgue_value_approximate_limit]: Giaquinta,
    Modica and Souček (1998), vol. II, p. 232, Lemma 1(i): a Lebesgue
    value [y] of [f] at [x] is an approximate limit of [f] at [x] in the
    sense of Federer (1969), 2.9.12, p. 158, with the centred closed
    balls of 3.1.2, p. 212. Blueprint lemma [lem:aplim]. *)
Theorem gms_lebesgue_value_approximate_limit (Y : metricType R)
    (f : X -> Y) (x : X) (y : Y) :
  (0 < n)%N -> gms_metric_lebesgue_value f x y ->
  is_measure_approximate_limit (Leb : set MT -> \bar R)
    (@centered_closed_ball_relation R MT) (partial_function_total f) x y.
Proof.
move=> hn hL W hW.
have hm := euclidean_lebesgue_is_measure R n.
have [eps heps0 hball] := (metricType_numDomainType.nbhs_mdistP y W).1 hW.
have heps : 0 < eps := heps0.
pose A := ~` partial_function_preimage (partial_function_total f) W.
pose g z := mdist (f z) y.
have hA z : A z -> eps <= g z.
  move=> hz; rewrite leNgt; apply/negP=> hlt; apply: hz.
  exists (f z); split=> //; apply: hball.
  by rewrite /= metric_sym.
pose psi := measure_restrict (Leb : set MT -> \bar R) A.
have hratio (r : R) : 0 < r ->
    partial_function_graph (measure_ratio_function psi Leb)
      (metric_closed_ball (x : MT) r)
      (psi (metric_closed_ball (x : MT) r) /
        Leb (metric_closed_ball (x : MT) r))%E.
  move=> hr; apply: measure_ratio_positive_finite_denominator.
    exact: euclidean_closed_ball_positive.
  by rewrite euclidean_closed_ball_normalized_volume ?ltW.
apply: (@covering_finite_limit_of_small_values R MT
  (@centered_closed_ball_relation R MT) (measure_ratio_function psi Leb) x 0).
  apply: (covering_relation_fine_mono _ (@centered_closed_balls_fine R MT x)).
  move=> S [r [hr ->]]; split; first by exists r.
  by eexists; exact: hratio r hr.
move=> e he.
pose c : R := 2 ^+ n.+2.
have hc : 0 < c by rewrite exprn_gt0.
pose eta := e * eps / c.
have heta : 0 < eta by apply: divr_gt0 => //; exact: mulr_gt0.
have [d [hd hsmall]] := hL eta heta.
exists (d / 2); split; first exact: divr_gt0.
move=> S v [r [hr eS]] hdiam hv; subst S.
have hrd : r < d / 2.
  have := gms_closed_ball_diameter_lower x hn (ltW hr).
  move=> /le_lt_trans /(_ hdiam); by rewrite lte_fin.
have hs : 0 < 2 * r by apply: mulr_gt0.
have hsd : 2 * r < d by move: hrd; rewrite ltr_pdivlMr //; lra.
have [hLs hNs] := hsmall (2 * r) hs hsd.
pose U := [set z : T | NX (z - x) < 2 * r].
have hcheb := gms_lone_chebyshev (measure_restrict_is_measure hm U)
  (divr_gt0 heps (ltr0n R 2)) (fun z => mdist_ge0 _ _) hLs.
have hsub : A `&` metric_closed_ball (x : MT) r `<=`
    U `&` [set z | eps / 2 < g z].
  move=> z [hAz hz]; split.
    rewrite /U /= -inner_normN opprB.
    move: hz; rewrite /metric_closed_ball /= inner_metric_distanceE=> hz.
    by apply: le_lt_trans hz _; lra.
  by rewrite /=; have := hA z hAz; have := heps; lra.
have hmono := measure_mono hm hsub.
have hB := euclidean_closed_ball_normalized_volume x (ltW hr).
have hev := partial_function_single_valued hv (hratio r hr).
have homega : 0 < omega by have [_ ?] := euclidean_unit_ball_volumeE R n.
have hrn : 0 < omega * r ^+ n by rewrite mulr_gt0 // exprn_gt0.
have hpsi : (psi (metric_closed_ball (x : MT) r) <=
    (e / 2 * (omega * r ^+ n))%:E)%E.
  apply: le_trans hmono _; apply: le_trans hcheb _.
  rewrite lee_fin ler_pdivrMr; last exact: divr_gt0 heps (ltr0n R 2).
  apply: le_trans hNs _.
  rewrite le_eqVlt; apply/orP; left; apply/eqP.
  have h2 : (2 : R) ^+ n != 0 by rewrite expf_neq0 // pnatr_eq0.
  rewrite /eta /c exprMn !exprSr.
  by field.
have hP0 : (0 <= psi (metric_closed_ball (x : MT) r))%E.
  exact: (measure_nonnegative (measure_restrict_is_measure hm A)).
have hPf : psi (metric_closed_ball (x : MT) r) \is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hpsi) ?ltry.
have eP := fineK hPf.
have hp0 : 0 <= fine (psi (metric_closed_ball (x : MT) r)) by rewrite fine_ge0.
have hpb : fine (psi (metric_closed_ball (x : MT) r)) <=
    e / 2 * (omega * r ^+ n) by rewrite -lee_fin eP.
rewrite hev hB -eP inver (gt_eqF hrn) -EFinM !lte_fin !add0r.
split.
  apply: (@lt_le_trans _ _ 0); first by rewrite oppr_lt0.
  by rewrite mulr_ge0 // invr_ge0 ltW.
rewrite ltr_pdivrMr //; apply: le_lt_trans hpb _.
by rewrite ltr_pM2r //; lra.
Qed.

End ApproximateLimit.
