(** Menne (2013), proof of Theorem 3.4, p. 724.
    The quadratic Poincaré estimate on the zero-trace
    correction controls its actual L1 value moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric EllipticL2 RealMetricBackground
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableNormedFunctionUP MeasurableNormSuperlevels
  TotalScalarMeasurability PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  ConjugateExponents RealPower RealPowerNaturalHausdorff RealPowerSuccessor SobolevSquareIntegral
  MeasureIntegralUniqueness TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevLonePassage PotentialLpHolder.
From Menne2013 Require Import InteriorLpQuadraticBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorValueLoneBound.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hV : is_inner_product dot.
Local Notation N := (inner_norm hV).
Local Notation hN := (inner_norm_real_norm hV).
Local Notation T := (inner_metric_space hV).
Local Notation S := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I F b := (is_measure_integral mu (real_total_integrand F) b%:E).

Theorem menne_3_4_quadratic_value_lone_bound (u : X -> T) a mass :
  0 <= mass -> mu setT=mass%:E ->
  is_measure_measurable_function mu (partial_function_total u) ->
  I (fun x => (N (u x))^+2) a ->
  exists b, I (fun x => N (u x)) b /\ b <= Num.sqrt mass*Num.sqrt a.
Proof.
move=> hm0 hmE hu ha.
pose F x := N (u x).
have hF0 x : 0 <= F x := inner_norm_nonnegative hV (u x).
have ha0 : 0 <= a.
  have h := @total_integral_nonnegative R X mu _ _ hm (fun x => sqr_ge0 (F x)) ha.
  by move: h; rewrite lee_fin.
have huN := @elliptic_inner_norm_measurable R X mu V dot hV _ hm hu.
have hM := @measurable_norm_function R X V N hN mu hm (partial_function_total (u : X -> S)) huN.
have hData : is_measure_measurable_function mu (total_scalar_function F).
  apply: (@real_total_scalar_measurable R X mu hm).
  apply: (measurable_function_graph_equivalent _ hM)=> x z.
  change ((exists v : S, u x=v /\ N v=z) <-> F x=z).
  by split; [move=> [v [<- hv]]|move=> e; exists (u x : S)].
have hP : I (fun x => real_power `|F x| 2) a.
  apply: (measure_integral_graph_equivalent _ ha)=> x z.
  by rewrite !real_total_integrand_graph (ger0_norm (hF0 x)) real_power_natural_exponent.
have [hLp hNorm] := @gt_scalar_lp_of_power R X mu hm 2 F a (ler1n R 2) ha0 hData hP.
have [b [hb hB]] := @gt_7_5_finite_mass_lone_bound R X mu hm 2 (ltr1n R 2) mass F hm0 hmE hLp.
have ef : (fun x => `|F x|) = F by apply: funext=> x; rewrite ger0_norm.
rewrite ef in hb.
exists b; split; first exact hb.
have eQ : finite_conjugate_exponent (2:R) = 2.
  have e : (2:R)-1 = 1 by ring.
  by rewrite /finite_conjugate_exponent e invr1 mulr1.
apply: le_trans (ler_norm b) _.
by rewrite eQ hNorm !sobolev_square_root_power in hB.
Qed.
Theorem menne_3_4_zero_trace_correction_lone (u : X -> T) (F : X -> R) p mass r a b :
  2 <= p -> 0 < mass -> 0 < r -> mu setT=mass%:E ->
  is_measure_measurable_function mu (partial_function_total u) ->
  I (fun x => (N (u x))^+2) a ->
  total_scalar_lp mu p%:E F -> (forall x, 0 <= F x) ->
  I (fun x => (F x)^+2) b -> a <= r^+2*b ->
  exists c, I (fun x => N (u x)) c /\
    c <= r*real_power mass (1-p^-1)*finite_total_scalar_lp_norm mu p%:E F.
Proof.
move=> hp hMass hr hVolume hu ha hFp hF0 hb hPoinc.
have [c [hc hC]] := menne_3_4_quadratic_value_lone_bound (ltW hMass) hVolume hu ha.
have [q [hq [hq0 hQ]]] := @menne_3_4_finite_lp_square_moment R X mu hm p mass F hp hMass hVolume hFp hF0.
have eQ := EFin_inj (measure_integral_unique hq hb).
rewrite eQ in hq0 hQ.
have ha0 : 0 <= a.
  have h := @total_integral_nonnegative R X mu _ _ hm (fun x => sqr_ge0 (N (u x))) ha.
  by move: h; rewrite lee_fin.
have hP : Num.sqrt a <= r*Num.sqrt b.
  by rewrite -(ler_sqr (sqrtr_ge0 _) (mulr_ge0 (ltW hr) (sqrtr_ge0 _)))
    exprMn (sqr_sqrtr ha0) (sqr_sqrtr hq0).
have h := le_trans hC (le_trans (ler_wpM2l (sqrtr_ge0 mass) hP)
  (ler_wpM2l (sqrtr_ge0 mass) (ler_wpM2l (ltW hr) hQ))).
pose cF := finite_total_scalar_lp_norm mu p%:E F.
have eM : Num.sqrt mass * (r*(real_power mass (2^-1-p^-1)*cF)) =
    r*(real_power mass 2^-1 * real_power mass (2^-1-p^-1))*cF
  by rewrite sobolev_square_root_power ?ltW //; ring.
have eTwo : (2:R)^-1+(2:R)^-1 = 1.
  apply: (mulfI (lt0r_neq0 (ltr0n R 2))).
  by rewrite mulrDr !mulfV ?pnatr_eq0 // mulr1.
rewrite -/cF eM -(@real_power_add_exponents_positive R mass _ _ hMass)
  addrA eTwo in h.
by exists c.
Qed.
End InteriorValueLoneBound.
