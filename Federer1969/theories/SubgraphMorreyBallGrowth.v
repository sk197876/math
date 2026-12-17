(** Federer (1969), 4.5.15, p. 511. Apply Hölder to the
    characteristic function of the closed ball and recognise
    its volume by 2.10.35, p. 197. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueBoxes MetricClosedBalls TopologicalBorel
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  MeasureCharacteristicIntegral MeasureHolderScalar MeasureLpNorm MeasureLpPowerIntegral
  MeasureDensity MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialScalarProduct SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasurableNormedCharacteristic
  RealPower ExtendedPositivePower TotalScalarLpUP SubgraphMorreyVolumeExponent MeasureHolderFiniteSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyBallGrowth.
Variable R : realType.
Variable n : nat.
Hypothesis hn : (0<n)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hL := (@euclidean_lebesgue_is_measure R n).
Local Notation α := (@euclidean_unit_ball_volume R n).
Variable p : R.
Hypothesis hp : (n%:R:R)<p.
Variable g : X -> R.
Hypothesis hg : is_measure_measurable_function Leb (total_scalar_function g).
Variable D : R.
Hypothesis hD : 0<=D.
Hypothesis hNorm : @measure_lp_norm R X R^o Leb (fun x : R^o => `|x|) p (total_scalar_function g) =
  (real_power D p^-1)%:E.
Local Notation δ := (1-n%:R/p).
Local Notation γ := (real_power (D/α) p^-1).

(** Source for [subgraph_morrey_ball_growth]: the exact
    growth estimate fed into 4.3.10 in the proof of Federer
    4.5.15, p. 511. *)
Theorem subgraph_morrey_ball_growth (y : X) (r : R) : 0<r ->
  exists c : R, is_measure_subset_integral Leb (metric_closed_ball y r)
      (real_total_integrand g) c%:E /\
    `|c| <= γ * α * real_power r (n%:R-1+δ).
Proof.
move=> hr.
have hN1 : (1:R)<=n%:R by change ((1%:R:R)<=n%:R); rewrite ler_nat.
have hp1 : 1<p := le_lt_trans hN1 hp.
have hp0 : 0<p := lt_trans ltr01 hp1.
pose b := 1-p^-1.
pose q := b^-1.
have hb : 0<b by rewrite /b subr_gt0 -(div1r p) ltr_pdivrMr ?mul1r.
have hb1 : b<=1 by rewrite /b lerBlDr lerDl invr_ge0; exact: ltW hp0.
have hq : 1<=q by rewrite /q -div1r ler_pdivlMr ?mul1r.
have hpq : p^-1+q^-1 = 1 by rewrite /q /b invrK addrC subrK.
have hBall := @euclidean_closed_ball_normalized_volume R n y r (ltW hr).
have hB := euclidean_borel_measurable (closed_borel_set (@metric_closed_ball_closed R X y r)).
have [c [hCi hc]] := @measure_holder_on_finite_set R X Leb hL p q
  (real_power D p^-1) (α*r^+n) g (metric_closed_ball y r)
  (ltW hp1) hq hpq hB hBall hg hNorm.
exists c; split; first exact hCi.
have hα : 0<α := (@euclidean_unit_ball_volumeE R n).2.
change (`|c| <= γ * α * real_power r (n%:R-1+δ)).
rewrite [γ*α]mulrC.
rewrite -(@subgraph_morrey_ball_scaling R n p α D r hn hp hα hD hr).
by rewrite /q invrK in hc.
Qed.
End SubgraphMorreyBallGrowth.
