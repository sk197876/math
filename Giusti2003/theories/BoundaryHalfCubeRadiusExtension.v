(** Giusti (2003), section 10.3, the regular-boundary argument.
    A power bound on small half-cubes extends to the rest of the
    chart patch using its quadratic moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerProductUP InnerMetric InnerNorm MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP
  RadialHolderExtensionPolar RealPower RealPowerContinuity.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeRadiusExtension.
Variables (R : realType) (n : nat) (V : lmodType R).
Local Notation m := (n.+1).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Variable dot : V -> V -> R.
Hypothesis hV : is_inner_product dot.
Local Notation T := (inner_metric_space hV).
Local Notation N := (inner_norm hV).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hL := (@euclidean_lebesgue_is_measure R m).
Local Notation mu s := (measure_restrict Leb (Q s)).
Local Notation hm s := (measure_restrict_is_measure hL (Q s)).
Local Notation I s f a := (is_measure_integral (mu s) (real_total_integrand f) a%:E).
Local Notation M s f := (is_measure_measurable_function (mu s) (partial_function_total (f : E -> T))).
Local Notation Sq s f a := (M s f /\ I s (fun x => (N (f x))^+2) a).
Variable F : E -> V.
Variables (outer t0 beta b0 C : R).
Hypotheses (ht0 : 0 < t0) (hBeta : 0 < beta) (hC : 0 <= C)
  (hF : Sq outer F b0).
Local Notation pow s := (real_power s beta).

Local Lemma giusti_10_13_outer_moment_positive : 0 <= b0.
Proof.
have h := @total_integral_nonnegative R E (mu outer) _ _ (hm outer)
  (fun x => sqr_ge0 (N (F x))) hF.2.
by rewrite lee_fin in h.
Qed.

Local Lemma giusti_10_13_outer_moment_cap s :
  0 < s -> s <= outer -> t0 <= s ->
  exists b, Sq s F b /\ b <= (b0/pow t0)*pow s.
Proof.
move=> hs hS hST.
have hP := @real_power_strictly_positive R t0 beta ht0.
have hb0 := giusti_10_13_outer_moment_positive.
have hBt : 0 <= b0/pow t0 := divr_ge0 hb0 (ltW hP).
have hSub := @giusti_10_7_half_cube_nested R n s outer hS.
have [hS0 _] := @giusti_10_7_half_cube_volume R n s hs.
have [hf [b [hb hB]]] := @giusti_10_3_square_moment_restrict R E V dot hV Leb hL (Q outer) (Q s)
  hSub hS0 F b0 hF.1 hF.2.
exists b; split; first exact (conj hf hb).
apply: le_trans hB _.
have hBound := @real_power_monotone R t0 s beta (ltW ht0) hST hBeta.
have hT := @ler_wpM2l R _ hBt _ _ hBound.
by rewrite (divfK (lt0r_neq0 hP)) in hT.
Qed.

Theorem giusti_10_13_half_cube_raw_moment_extend :
  (forall t, 0 < t -> t < t0 -> exists b, Sq t F b /\ b <= C*pow t) ->
  forall s, 0 < s -> s <= outer -> exists b, Sq s F b /\ b <= (C+b0/pow t0)*pow s.
Proof.
move=> hSmall s hs hS.
have hP := @real_power_strictly_positive R t0 beta ht0.
have hb0 := giusti_10_13_outer_moment_positive.
have hBt : 0 <= b0/pow t0 := divr_ge0 hb0 (ltW hP).
case: (ltP s t0)=> hST.
- have [b [hb hB]] := @hSmall s hs hST.
  exists b; split; first exact hb.
  have hLe : C*pow s <= (C+b0/pow t0)*pow s.
    by rewrite (ler_pM2r (@real_power_strictly_positive R s beta hs)) lerDl.
  exact (le_trans hB hLe).
have [b [hb hB]] := @giusti_10_13_outer_moment_cap s hs hS hST.
exists b; split; first exact hb.
have hLe : (b0/pow t0)*pow s <= (C+b0/pow t0)*pow s.
  by rewrite (ler_pM2r (@real_power_strictly_positive R s beta hs)) lerDr.
exact (le_trans hB hLe).
Qed.

Theorem giusti_10_13_half_cube_centred_moment_extend :
  (forall t, 0 < t -> t < t0 -> exists v b, Sq t (fun x => F x-v) b /\ b <= C*pow t) ->
  forall s, 0 < s -> s <= outer -> exists v b, Sq s (fun x => F x-v) b /\ b <= (C+b0/pow t0)*pow s.
Proof.
move=> hSmall s hs hS.
have hP := @real_power_strictly_positive R t0 beta ht0.
have hb0 := giusti_10_13_outer_moment_positive.
have hBt : 0 <= b0/pow t0 := divr_ge0 hb0 (ltW hP).
case: (ltP s t0)=> hST.
- have [v [b [hb hB]]] := @hSmall s hs hST.
  exists v,b; split; first exact hb.
  have hLe : C*pow s <= (C+b0/pow t0)*pow s.
    by rewrite (ler_pM2r (@real_power_strictly_positive R s beta hs)) lerDl.
  exact (le_trans hB hLe).
have [b [hb hB]] := @giusti_10_13_outer_moment_cap s hs hS hST.
exists 0,b; split.
- have e : (fun x => F x-0) = F by apply: funext=> x; rewrite subr0.
  have eN := congr1 (fun f : E -> V => fun x => (N (f x))^+2) e.
  by rewrite e eN.
have hLe : (b0/pow t0)*pow s <= (C+b0/pow t0)*pow s.
  by rewrite (ler_pM2r (@real_power_strictly_positive R s beta hs)) lerDr.
exact (le_trans hB hLe).
Qed.
End BoundaryHalfCubeRadiusExtension.
