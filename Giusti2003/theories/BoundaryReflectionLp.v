(** Giusti (2003), Lemma 3.4, p. 96. Reflection multiplies
    the Lp norms of the value and of each weak partial by
    [2^(1/p)]. The normal partial uses odd reflection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions FiniteCoordinates MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureLpPowerIntegral MeasureLpNormUP PartialNormPower MeasurableFunctionUP VectorDaniellPairingMeasurability
  SummableRealFunctionUP SummableRealNormed ScalarCountableEmbedding PartialFunctionBasic RealNormUP NormMetric RealPower TotalScalarLpUP
  TotalScalarLpFiniteSeminorm TotalScalarLpNormLaws.
From GT2001 Require Import SobolevLonePassage PotentialLpHolder.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionLp.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (B : set E) (p mass : R).
Hypotheses (hB : measure_measurable Leb B) (hInvariant : forall x, B (Q x) <-> B x)
  (hp : 1 < p) (hMass0 : 0 <= mass).
Local Notation U := (B `&` [set x : E | 0 < x ord0]).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation L W f := (total_scalar_lp (mu W) p%:E f).
Local Notation N W f := (finite_total_scalar_lp_norm (mu W) p%:E f).
Hypothesis hMass : (mu U) setT = mass%:E.

Theorem giusti_3_4_reflection_lp (f : E -> R) (s : R) :
  L U f -> `|s| = 1 ->
  let v := (fun x : E => (if x ord0 < 0 then s else 1)*f (fold x)) in
  L B v /\ N B v = real_power 2 p^-1 * N U f.
Proof.
move=> hf hs v.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hpInv : 0 < p^-1 by rewrite invr_gt0.
have hz : (mu U) setT = mass%:E := hMass.
have [a [hA _]] := @gt_7_5_finite_mass_lone_bound R E (mu U) (hm U) p hp mass f hMass0 hz hf.
have hFM : is_measure_measurable_function (mu U) (real_total_integrand f).
  exact: (@scalar_real_integrand_measurable R E (mu U) (hm U) _ hf.2.1).
have [b [hF _]] := @real_total_dominated_integral R E (mu U) (hm U) f _ a hFM hA (fun x => lexx _).
have hV := @giusti_3_4_signed_reflection_integral R n B hB hInvariant f b s hF.
have hVM := @real_integrand_measurable_scalar_norm R E (mu B) (hm B) v hV.1.
pose t := N U f.
have eNorm := esym (@finite_total_scalar_lp_norm_exact R E (mu U) (hm U) p%:E f hf).
have ht : 0 <= t.
  have h := @total_scalar_lp_norm_nonnegative R E (mu U) (hm U) p%:E f hf.1 hf.2.1.
  by rewrite eNorm lee_fin in h.
have hP := @measure_power_integral_from_finite_lp_norm R E R^o NS GS
  (mu U) (hm U) p t (total_scalar_function f) (ltW hp) hf.2.1 eNorm.
have hPF : I U (fun x => real_power `|f x| p) (real_power t p).
  apply: (measure_integral_graph_equivalent _ hP)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  split; first by move=> [y [hy hz']]; change (f x=y) in hy; rewrite -hy in hz'.
  by move=> hx; exists (f x).
have hPV := @giusti_3_4_even_reflection_integral R n B hB hInvariant _ _ hPF.
have ePower : (fun x : E => real_power `|v x| p) = (fun x : E => real_power `|f (fold x)| p).
  apply: funext=> x; rewrite /v normrM; by case: (x ord0 < 0); rewrite ?hs ?normr1 mul1r.
have [hLp hNorm] := @gt_scalar_lp_of_power R E (mu B) (hm B) p v (2*real_power t p)
  (ltW hp) ltac:(by rewrite mulr_ge0 ?ler0n ?real_power_nonnegative) hVM
  (eq_ind_r (fun g => I B g _) hPV ePower).
split=> //.
rewrite hNorm real_power_product ?real_power_nonnegative ?ler0n //.
by rewrite real_power_positive_iterate // mulfV ?gt_eqF // real_power_one_exponent.
Qed.
End BoundaryReflectionLp.
