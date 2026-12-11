(** Federer (1969), 5.2.14, pp. 552–554: the Hölder estimate for the
    differential of a weak solution of a system with Hölder continuous
    coefficients, obtained from the conclusion of 5.2.13, p. 551. For
    m, n = m + k, c, M and delta with 0 < c <= M and 0 < delta < 1,
    and a number gamma with the property of 5.2.13, there exist
    epsilon > 0 and Gamma < oo such that
    (R - r)^(m/2+delta) h_delta[Df|B(b,r)] <=
      Gamma (|Df|_{b,R} + R^(m/2+delta) h_delta(Omega))
    for 0 < r < R, whenever f, Omega and A satisfy the hypotheses of
    5.2.14. The number mu of the proof is the supremum of the numbers
    (R - t)^(m/2+delta) h_delta[Df|B(b,t)] for 0 < t < R, and the
    inequality mu <= mu/2 + Delta_6 |Df|_{b,R} +
    Delta_7 R^(m/2+delta) h_delta(Omega) of 5.2.14 gives the
    conclusion. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  HilbertFormCompactness RealNormUP NormClassOneUP NormRegularity
  CoveringFamilyUP MetricClosedBalls CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm MeasureUP MeasureRestriction MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic EuclideanLebesgueDimensions
  EuclideanBallVolume RealPower RealPowerContinuity HolderConstant EllipticL2
  EllipticSystemForms EllipticTestGradient HarmonicHolderCoefficients
  FrozenSystemStatements HolderConstantCalculus Federer5214Constants
  Federer5214Lemmas Federer5214Step.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer5214.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).

(** Source for [federer_5_2_14_of_5_2_13]: Federer 5.2.14, p. 552,
    with its proof on pp. 552–554, from the conclusion of 5.2.13,
    p. 551. *)
Theorem federer_5_2_14_of_5_2_13 (c M delta gamma : R) :
  0 < c -> c <= M -> 0 < delta -> delta < 1 ->
  @federer_5_2_13_property R m k c M delta gamma ->
  exists eps Gamma : R,
    0 < eps /\ @federer_5_2_14_conclusion R m k c M delta eps Gamma.
Proof.
move=> hc hcM hd0 hd1 hgam.
set s := m%:R / 2 + delta.
have hs : 0 < s by rewrite /s ltr_wpDl // divr_ge0 // ler0n.
have hg1 : 0 < federer_5_2_14_gamma1 gamma.
  by rewrite /federer_5_2_14_gamma1 lt_max ltr01 orbT.
have hD2 : 0 < federer_5_2_14_Delta2 R m.
  by rewrite /federer_5_2_14_Delta2 ltr_wpDl // real_power_nonnegative.
have hsa : 0 < Num.sqrt (euclidean_unit_ball_volume R m).
  by rewrite sqrtr_gt0; exact: (euclidean_unit_ball_volumeE R m).2.
have hEps : 0 < federer_5_2_14_epsilon m delta gamma.
  rewrite /federer_5_2_14_epsilon invr_gt0 !mulr_gt0 //.
  by apply: real_power_strictly_positive; rewrite ltr0n.
have hD3 : 0 <= federer_5_2_14_Delta3 m c M.
  rewrite /federer_5_2_14_Delta3 mulr_ge0 //.
  exact: harmonic_holder_prefactor_nonnegative (sqrtr_ge0 _).
have hcc : 0 <= 2 ^+ m.+1 / c by rewrite divr_ge0 ?exprn_ge0 // ltW.
have h3s : 0 <= real_power 3 s := real_power_nonnegative _ _.
have hD6 : 0 <= federer_5_2_14_Delta6 m c M delta gamma.
  rewrite /federer_5_2_14_Delta6 addr_ge0 //.
    by rewrite /federer_5_2_14_Delta1 divr_ge0 ?real_power_nonnegative ?ltW.
  rewrite mulr_ge0 // /federer_5_2_14_Delta4 mulr_ge0 // addr_ge0 //.
  by rewrite mulr_ge0 // ltW.
have hD7 : 0 < federer_5_2_14_Delta7 m c M delta gamma.
  rewrite /federer_5_2_14_Delta7; apply: (lt_le_trans hg1).
  rewrite lerDl mulr_ge0 // /federer_5_2_14_Delta5.
  by apply: mulr_ge0; [exact: mulr_ge0 hD3 hcc|exact: sqrtr_ge0].
set D6 := federer_5_2_14_Delta6 m c M delta gamma in hD6 *.
set D7 := federer_5_2_14_Delta7 m c M delta gamma in hD7 *.
have hGamma : 0 < federer_5_2_14_Gamma m c M delta gamma.
  by rewrite /federer_5_2_14_Gamma mulr_gt0 // lt_max hD7 orbT.
exists (federer_5_2_14_epsilon m delta gamma).
exists (federer_5_2_14_Gamma m c M delta gamma); split=> //.
move=> b R0 f Om A hR0 hf hDfin hOmfin [hA [hAeps hAb]] hEll hAM hEq r hr hrR.
set Df := D (U b R0) f.
have [hOB hOE] := holder_constant_finite_value hOmfin.
set hO := fine _ in hOB hOE.
have hO0 : 0 <= hO := hOB.1.
have hMeas : is_measure_measurable_function
    (measure_restrict mu (U b R0)) (Ht Df).
  exact: elliptic_ball_l2_from_class_zero (fun x hx => hx)
    (elliptic_gradient_hilbert_continuous hf).
have hn := measure_restrict_is_measure hm (U b R0).
have hN0 : (0 <= elliptic_ball_l2_norm b R0 (Ht Df))%E :=
  elliptic_l2_norm_nonnegative hn hMeas.
rewrite hOE.
case hLc : (elliptic_ball_l2_norm b R0 (Ht Df)) hN0=> [L| |] hN0; last 2 first.
- rewrite addye // gt0_muley; first exact: leey.
  by rewrite lte_fin.
- by rewrite leeNy_eq in hN0.
rewrite lee_fin in hN0.
have [hUB hUE] := holder_constant_finite_value hDfin.
set hU := fine _ in hUB hUE.
have hct t : 0 < t -> t < R0 ->
    exists h, holder_constant (B b t) (Df : T -> TH) delta = h%:E /\
      0 <= h /\ h <= hU.
  move=> ht htR.
  have hle : (holder_constant (B b t) (Df : T -> TH) delta <= hU%:E)%E.
    rewrite -hUE; apply: holder_constant_subset=> x hx.
    exact: le_lt_trans hx htR.
  have [hB hBE] := holder_constant_finite_value (le_lt_trans hle (ltry _)).
  exists (fine (holder_constant (B b t) (Df : T -> TH) delta)).
  split=> //; split; first exact: hB.1.
  by rewrite -lee_fin -hBE.
pose E := [set x : R | exists t, (0 < t /\ t < R0) /\
  x%:E = ((real_power (R0 - t) s)%:E *
    holder_constant (B b t) (Df : T -> TH) delta)%E].
have hEge t : 0 < t -> t < R0 -> 0 <= real_power (R0 - t) s.
  by move=> _ _; exact: real_power_nonnegative.
have hR02 : 0 < R0 / 2 by rewrite divr_gt0.
have hR02R : R0 / 2 < R0 by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
have [h2 [hh2 [h20 _]]] := hct _ hR02 hR02R.
have hE0 : E (real_power (R0 - R0 / 2) s * h2).
  by exists (R0 / 2); split=> //; rewrite hh2 EFinM.
have hEub : ubound E (real_power R0 s * hU).
  move=> x [t [[ht htR] hx]].
  have [h [hh [h0 hhU]]] := hct t ht htR.
  rewrite hh -EFinM in hx; rewrite (EFin_inj hx).
  apply: ler_pM=> //; first exact: real_power_nonnegative.
  apply: real_power_monotone=> //; first by rewrite subr_ge0 ltW.
  by rewrite lerBlDr lerDl ltW.
have hsup : has_sup E by split; [exists (real_power (R0 - R0 / 2) s * h2)|
  exists (real_power R0 s * hU)].
set mu0 := sup E.
have hmu t : 0 < t -> t < R0 ->
    ((real_power (R0 - t) s)%:E *
      holder_constant (B b t) (Df : T -> TH) delta <= mu0%:E)%E.
  move=> ht htR.
  have [h [hh _]] := hct t ht htR.
  rewrite hh -EFinM lee_fin; apply: (sup_upper_bound hsup).
  by exists t; split=> //; rewrite hh EFinM.
have hmu0 : 0 <= mu0.
  apply: le_trans (sup_upper_bound hsup hE0).
  by apply: mulr_ge0=> //; exact: real_power_nonnegative.
have hStep t (ht : 0 < t) (htR : t < R0) :=
  federer_5_2_14_step hc hcM hd0 hd1 hgam hR0 hf hDfin hOE hAeps hAb hEll
    hAM hEq hLc hmu0 hmu ht htR.
have hmuK : mu0 <= mu0 / 2 + D6 * L + D7 * (real_power R0 s * hO).
  apply: ge_sup; first by exists (real_power (R0 - R0 / 2) s * h2).
  move=> x [t [[ht htR] hx]].
  by rewrite -lee_fin hx; exact: hStep.
apply: le_trans (hmu r hr hrR) _.
change (mu0%:E <= (federer_5_2_14_Gamma m c M delta gamma *
  (L + real_power R0 s * hO))%:E)%E.
rewrite lee_fin /federer_5_2_14_Gamma -/D6 -/D7.
have h6 : D6 <= Num.max D6 D7 by rewrite le_max lexx.
have h7 : D7 <= Num.max D6 D7 by rewrite le_max lexx orbT.
have hK0 : 0 <= real_power R0 s * hO.
  exact: mulr_ge0 (real_power_nonnegative _ _) hO0.
have h6L : D6 * L <= Num.max D6 D7 * L by apply: ler_wpM2r.
have h7K : D7 * (real_power R0 s * hO) <=
    Num.max D6 D7 * (real_power R0 s * hO) by apply: ler_wpM2r.
lra.
Qed.
End Federer5214.
