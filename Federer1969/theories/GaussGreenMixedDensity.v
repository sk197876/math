(** Federer (1969), 4.5.6(3), p. 479. A point with positive upper
    Lebesgue density for both phases has positive upper density of
    the actual boundary variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric HilbertFormCompactness
  NormDifferentialUP NormOpenDomainLaws MetricClosedBalls MetricDensities
  MetricDensityZero MetricDensityZeroPowerMass MetricDensityNumericalBounds
  MeasureUP MeasureBasic MeasureRestriction PartialFunctionUP
  EuclideanLebesgueDimensions
  EuclideanBallVolume ExtendedRealOrderTopology CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion CurrentAmbientVariation
  EuclideanCharacteristicCurrent
  SubgraphCoreBallVolumeRadius GaussGreenBallFractions
  SubgraphCoreRelativePerimeter.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenMixedDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation alpha k := (euclidean_unit_ball_volume R k).
Local Notation hFull := (fun (x : R_n R n) (_ : True) =>
  @norm_full_domain_interior R (R_n R n) NX x).
Variable A : set X.
Hypothesis hA : measure_measurable Leb A.
Local Notation BD := (@current_boundary R h2 n j setT hFull
  (@euclidean_characteristic_current R h2 n A hA)).
Hypothesis hBD : @is_integration_representable_current R h2 n j setT hFull BD.
Local Notation G := (@current_ambient_variation R h2 n j BD hBD).
Local Notation upper a := (@upper_metric_density R XT j G a).
Local Notation B a r := ([set x : X | NX (x - a) < r]).

(** Source for [gauss_green_mixed_upper_density_positive]: the
    density inference in 4.5.6, p. 479, from small balls with a
    fixed positive relative volume in each phase. *)
Theorem gauss_green_mixed_upper_density_positive (a : X) :
  (0 < upper_metric_density n (measure_restrict Leb A) a)%E ->
  (0 < upper_metric_density n (measure_restrict Leb (~` A)) a)%E ->
  (0 < upper a)%E.
Proof.
move=> hLeft hRight.
have hHalf : 0 < (1/2:R) by rewrite divr_gt0 // ltr0n.
pose lo := upper_metric_density n (measure_restrict Leb A) a.
pose hi := upper_metric_density n (measure_restrict Leb (~` A)) a.
have hMin : (0 < Order.min lo (Order.min hi (1/2:R)%:E))%E.
  by rewrite !lt_min lte_fin hLeft hRight hHalf.
have [p [hp hBound]] := @extended_rationals_order_dense R _ _ hMin.
pose q : R := ratr p.
have hq : 0 < q by move: hp; rewrite lte_fin.
have /andP [hQ1 /andP [hQ2 hQ3]] :
    ((q%:E < lo) && ((q%:E < hi) && (q%:E < (1/2:R)%:E)))%E.
  by move: hBound; rewrite !lt_min.
have hqhalf : 0 < q < 1 / 2 by apply/andP; split=> //; move: hQ3; rewrite
  lte_fin.
have [hG _] := @current_ambient_variation_laws R h2 n j BD hBD.
have hNonneg := (@metric_densities_nonnegative R [the metricType R of XT]
  j G a hG).2.
case: (ltP 0%E (upper a)) => // hNot.
exfalso.
have hZero : upper a = 0%E.
  by apply/eqP; rewrite eq_le hNot hNonneg.
pose c := alpha n * q ^+ 2 / (2 * 2 ^+ n).
have hAlpha : 0 < alpha n := (euclidean_unit_ball_volumeE R n).2.
have hTwo : (0 : R) < 2 by rewrite ltr0n.
have hc : 0 < c := divr_gt0 (mulr_gt0 hAlpha (exprn_gt0 2 hq))
  (mulr_gt0 hTwo (exprn_gt0 n hTwo)).
pose e := c / (2 * 3 ^+ j).
have hThree : (0 : R) < 3 by rewrite ltr0n.
have he : 0 < e := divr_gt0 hc (mulr_gt0 hTwo (exprn_gt0 j hThree)).
have eT : measure_restrict G setT = G by apply: funext=>
  S; rewrite /measure_restrict setTI.
have hDensity : partial_function_graph
    (@metric_density R XT j (measure_restrict G setT)) a 0%E.
  rewrite eT; exact: (@metric_density_zero_iff_upper_zero R XT j G a hG).2
    hZero.
have [d [hd hSmall]] := @metric_zero_density_small_power_mass R
  [the metricType R of XT] j G setT a hG hDensity e he.
have hd3 : 0 < d / 3 by rewrite divr_gt0 // ltr0n.
have [r [/andP [hr hrd] [hP hN]]] :=
  @gauss_green_ball_fractions_mixed R n (ltn0Sn j) A a q hA hqhalf hQ1 hQ2 (d/3)
    hd3.
have hFrac (E : set X) : q <= @gauss_green_ball_fraction R n E a r ->
    ((q * (alpha n * r ^+ n))%:E <= Leb (B a r `&` E))%E.
  move=> h; rewrite setIC (@subgraph_core_restricted_radius_volume_open R n
    (ltn0Sn j) E a r hr) lee_fin.
  move: h; rewrite /gauss_green_ball_fraction ler_pdivlMr.
    by [].
  exact: (@metric_ball_density_denominator_positive R n r hr).
have hP' := hFrac A hP; have hN' := hFrac (~` A) hN.
have hLarge := @subgraph_core_relative_perimeter_fraction R h2 j A hA hBD
  a r q hr hq hP' hN'.
have h3rd : 0 < 3*r <= d by apply/andP; split; lra.
have hLocal := hSmall (3*r) h3rd.
rewrite setTI in hLocal.
have hBall : B a (3*r) `<=` @metric_closed_ball R XT a (3*r).
  by move=> x; rewrite /metric_closed_ball /= real_norm_metric_distanceE
    -[a-x]opprB inner_normN=> /ltW.
have htight := le_trans hLarge (le_trans (measure_mono hG hBall) hLocal).
change (is_true ((c * r^+j)%:E <= (e * (3*r)^+j)%:E)%E) in htight.
rewrite lee_fin exprMn mulrA in htight.
have er : e * 3 ^+ j = c / 2.
  have eSplit : e = c / 2 / 3 ^+ j by rewrite /e invfM mulrA.
  by rewrite eSplit divfK ?(gt_eqF (exprn_gt0 j hThree)).
rewrite er (ler_pM2r (exprn_gt0 j hr)) in htight.
clear -hc htight; lra.
Qed.
End GaussGreenMixedDensity.
