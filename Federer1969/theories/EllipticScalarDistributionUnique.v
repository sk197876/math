(** Federer (1969), 5.2.2, p. 533. A continuous
    scalar density on the original open set is
    determined pointwise by its distribution. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP RealMetricBackground
  MetricClosedBalls Distributions MeasureIntegralUP MeasureSubsetIntegral RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic
  EllipticScalarLimitDifferential EllipticPositiveTest EllipticTestAverageBound
  EllipticDistributionLimitUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarDensityUnique.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hI := (@euclidean_inner_productP R m).
Local Notation XT := (inner_metric_space hI).
Local Notation NX := (inner_norm hI).
Local Notation GX := (inner_norm_real_norm hI).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation DD := (@distribution_space R X R^o _ _ GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation dv := (@distribution_value R X R^o _ _ GX GS U hU).

(** Source for [elliptic_continuous_scalar_test_values_unique]:
    the uniqueness assertion at the end of Federer 5.2.2,
    p. 533. A normalized positive test in a small ball
    approximates the value at its centre. *)
Theorem elliptic_continuous_scalar_test_values_unique (f g : XT -> S) :
  (forall x, U x -> f @ nbhs x --> f x) ->
  (forall x, U x -> g @ nbhs x --> g x) ->
  (forall psi : DT, exists a : R,
    is_measure_subset_integral mu U (real_total_integrand (fun x => f x*tv psi x)) a%:E /\
    is_measure_subset_integral mu U (real_total_integrand (fun x => g x*tv psi x)) a%:E) ->
  forall b, U b -> f b = g b.
Proof.
move=> hf hg hT b hb.
have [e|hn] := eqVneq (f b) (g b); first exact: e.
exfalso.
pose d := `|f b-g b|.
have hd : 0 < d by rewrite /d normr_gt0 subr_eq0.
have hd4 : 0 < d/4 by rewrite divr_gt0 // ltr0n.
have hNf := @nbhsx_ballx R S (f b) (d/4) hd4.
have hNg := @nbhsx_ballx R S (g b) (d/4) hd4.
have [rf hrf hF] := proj1 (metricType_numDomainType.nbhs_mdistP b _) (hf b hb _ hNf).
have [rg hrg hG] := proj1 (metricType_numDomainType.nbhs_mdistP b _) (hg b hb _ hNg).
have [r0 [hr0 [_ hB0]]] := @elliptic_compact_ball_inside R m U hU b hb.
pose r := Num.min (Num.min rf rg) r0.
have hr : 0 < r by rewrite /r !lt_min hrf hrg hr0.
have hR0 : r <= r0 by rewrite /r ge_min lexx orbT.
have hRf : r <= rf by rewrite /r !ge_min lexx.
have hRg : r <= rg by rewrite /r !ge_min lexx orbT.
have hBU : [set x : X | NX (x-b)<=r] `<=` U.
  move=> x hx; apply: hB0.
  rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
  exact: (le_trans hx hR0).
have [psi [hPos [hOff hMass]]] := @elliptic_positive_unit_test R m U hU b r hr hBU.
have hZero x : ~ U x -> tv psi x = 0.
  move=> hx; apply: hOff.
  rewrite leNgt; apply/negP=> hlt; exact: hx (hBU x (ltW hlt)).
have [a [haF haG]] := hT psi.
have hWhole (q : XT -> S) : is_measure_subset_integral mu U
    (real_total_integrand (fun x => q x*tv psi x)) a%:E ->
    is_measure_integral mu (real_total_integrand (fun x => q x*tv psi x)) a%:E.
  have hOffU x : ~ U x -> q x*tv psi x=0.
    by move=> hx; rewrite (hZero x hx) mulr0.
  exact: (@real_subset_integral_total R XT mu U _ _ a%:E (fun _ _ => erefl _) hOffU).1.
have hDifference := @real_total_integral_subtract R XT mu (euclidean_lebesgue_is_measure R m)
  (fun x => f x * tv psi x) (fun x => g x * tv psi x) a a (hWhole f haF) (hWhole g haG).
have hIdentity : (fun x => f x * tv psi x-g x * tv psi x) =
    (fun x => (f x-g x)*tv psi x).
  by apply: funext=> x; rewrite mulrBl.
rewrite hIdentity subrr in hDifference.
have hSmall x : tv psi x != 0 -> `|(f x-g x)-(f b-g b)| <= d/2.
  move=> hx.
  have hxR : NX (x-b) < r.
    rewrite ltNge; apply/negP=> hxR; by move: hx; rewrite (hOff x hxR) eqxx.
  have hxB : mdist b x < r by rewrite metric_sym inner_metric_distanceE.
  have hFx := hF x (lt_le_trans hxB hRf).
  have hGx := hG x (lt_le_trans hxB hRg).
  change (ball (f b) (d/4) (f x)) in hFx.
  change (ball (g b) (d/4) (g x)) in hGx.
  have hFdist : `|f b-f x| < d/4 := hFx.
  have hGdist : `|g b-g x| < d/4 := hGx.
  have heq : (f x-g x)-(f b-g b)=(f x-f b)+(g b-g x) by ring.
  rewrite heq.
  apply: le_trans (ler_normD _ _) _.
  rewrite [`|f x-f b|]distrC.
  have hh := ltrD hFdist hGdist.
  have hD : d/4+d/4=d/2 by lra.
  by rewrite hD in hh; exact: ltW hh.
have hD2 : 0 <= d/2 by rewrite divr_ge0 ?ltW ?ler0n.
have hBound := @elliptic_positive_test_average_bound R XT mu
  (euclidean_lebesgue_is_measure R m) (tv psi) (fun x => f x-g x) b (d/2) 0
  hPos hD2 hSmall hMass hDifference.
rewrite sub0r normrN -/d in hBound.
lra.
Qed.
(** Source for [elliptic_continuous_scalar_distribution_unique]:
    the density in the conclusion of Federer 5.2.2, p. 533,
    is uniquely determined on its original open domain by
    its evaluations on the original compact tests. *)
Theorem elliptic_continuous_scalar_distribution_unique (T : DD) (f g : XT -> S) :
  (forall x, U x -> f @ nbhs x --> f x) ->
  (forall x, U x -> g @ nbhs x --> g x) ->
  @is_elliptic_scalar_distribution_density R m U hU T f ->
  @is_elliptic_scalar_distribution_density R m U hU T g ->
  forall b, U b -> f b = g b.
Proof.
move=> hf hg hF hG.
apply: (@elliptic_continuous_scalar_test_values_unique f g hf hg)=> p.
exists (dv T p); split; [exact: hF p|exact: hG p].
Qed.
End ScalarDensityUnique.
