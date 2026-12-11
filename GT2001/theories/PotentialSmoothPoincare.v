(** Gilbarg and Trudinger (2001), (7.37), p. 161.
    The actual signed potential representation and the weighted
    Hölder estimate prove the smooth Poincaré inequality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanBallVolume
  EuclideanDistributionMeasureContext HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormClassOneUP NormClassZeroTopology NormMetricContinuity Hom
  SmoothCompactSet RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel BorelRegularMeasureUP BorelRegularRestriction TopologicalProductMaps
  ProductMeasure ProductBorelRegularity MeasureUP MeasureRestriction MeasureIntegralUP
  ConjugateExponents RealPower SummableRealFunctionUP SummableRealNormed.
From GT2001 Require Import SobolevClassicalGradient PotentialPoincareLp.
From GT2001 Require Import PotentialCompactDerivative PotentialSmoothCompact
  PotentialRadialMeasurability PotentialGradientLength PotentialKernelPower PotentialPowerBorel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothPoincare.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Local Notation ST := (real_norm_metric_space GS).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set T.
Hypothesis hBorel : borel_set U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (v p : R).
Local Notation rho := (real_power (v/omega) (n%:R)^-1).
Local Notation q := (finite_conjugate_exponent p).
Local Notation K := (fun z : T*T => (real_power (NX (z.1-z.2)) (1-n%:R) : M)).
Local Notation pow s := (real_power `|s| p).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (u : X -> R^o) (D : X -> Hom X R^o).
Variable C : smooth_compact_set GX setT.
Hypotheses (hD : is_norm_class_one_field NX NS setT u D)
  (hC : smooth_compact_carrier C `<=` U)
  (hOff : forall x, ~ smooth_compact_carrier C x -> u x = 0).
Local Notation f := (fun x : T => (NX (@gt_classical_gradient R n D x) : M)).

Theorem gt_7_37_smooth_compact_poincare a :
  (0 < n)%N -> 0 < v -> 1 < p -> Leb U = v%:E ->
  It (fun x => pow (f x)) a ->
  exists b : R, It (fun x => pow (u x)) b /\ 0 <= b <= real_power rho p*a.
Proof.
move=> hn hv hp hVolume hInt.
have hUM := borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R n) hBorel.
have hReg := @borel_regular_restrict_borel R T Leb hLeb (euclidean_lebesgue_borel_regular R n) U hBorel.
have hf : is_borel_function f := @gt_7_14_gradient_length_borel R n D u hD.
have hf0 x : 0 <= f x := inner_norm_nonnegative hX _.
have hpF : is_borel_function (fun x => (pow (f x) : M)).
  have e : (fun x : T => (pow (f x) : M)) = (fun x : T => (real_power (f x) p : M)).
    by apply: funext=> x; rewrite ger0_norm.
  rewrite e; exact: (@gt_7_12_power_borel R T f hf hf0 p).
have hJoint : is_borel_function (fun z : T*T => ((pow (f z.2))*(K z) : M)).
  apply: borel_finite_real_product; last exact: (@gt_7_12_order_one_kernel_borel R n).
  exact: (@borel_function_composition TT T M (fun z : T*T => z.2) _
    (continuous_borel_function (@second_projection_continuous T T)) hpF).
have [B hBase] := @euclidean_countable_open_base R n.
have hProduct := @product_measure_borel_regular R T T mu mu hm hm B B hBase hBase hReg hReg.
have hU : is_borel_function (u : T -> M).
  apply: continuous_borel_function=> x.
  have hx := @norm_class_zero_continuous_at R X R^o NX NS GX GS setT u x
    (norm_class_one_zero hD) Logic.I.
  exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (continuous_comp hx (@scalar_norm_to_line_continuous R (u x)))).
pose c := n%:R*omega.
have hCU : is_borel_function (fun x : T => (c*u x : M)).
  apply: borel_finite_real_product=> //.
  apply: continuous_borel_function; exact: cst_continuous.
have hAbs : continuous (fun r : M => (`|r| : M)).
  move=> r.
  exact: (continuous_comp (@scalar_line_to_norm_continuous R r)
    (@real_norm_metric_norm_continuous R R^o NS GS r)).
have hAbU := @borel_function_composition T M M (fun x : T => (c*u x : M))
  (fun r : M => (`|r| : M)) hCU (continuous_borel_function hAbs).
have hPowU := @gt_7_12_power_borel R T (fun x => (`|c*u x| : M)) hAbU
  (fun _ => normr_ge0 _) p.
have hSec x t := @gt_7_12_order_one_kernel_section_power R n x t.
apply: (@gt_7_37_smooth_lp_poincare R n U v p f u D a hn hv hp hUM hVolume hf0).
- exact: (@gt_7_14_gradient_length_bound R n D).
- move=> y hy; apply: (@gt_7_14_derivative_zero_off_compact R n C u D hD hOff y).
  by move=> h; exact: hy (@hC y h).
- move=> x _; exact: (@gt_7_14_smooth_compact_potential R n C u D hD hOff x hn).
- exact: hInt.
- exact: (@gt_7_14_borel_integrand R TT _ (product_measure_is_measure hm hm) hProduct _ hJoint).
- exact: (@gt_7_14_borel_integrand R T mu hm hReg _ hPowU).
- move=> x _; apply: (@real_integrand_measurable_scalar_norm R T mu hm).
  exact: (@gt_7_14_borel_integrand R T mu hm hReg _ (hSec x q^-1)).
move=> x _; apply: (@real_integrand_measurable_scalar_norm R T mu hm).
apply: (@gt_7_14_borel_integrand R T mu hm hReg).
exact: (@borel_finite_real_product R T _ _ (hSec x p^-1) hf).
Qed.
End SmoothPoincare.
