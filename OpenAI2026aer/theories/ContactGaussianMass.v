(** OpenAI (2026), Lemma 4.1. The Euclidean Gaussian
    has integral one. Identify the two expressions for pi
    before applying the dilation formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology normedtype ring lra.
From Federer Require Import RealMetricBackground GrassmannAbbreviations
  InnerNorm InnerMetric EuclideanInnerProduct EuclideanAdditiveGroup
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  EuclideanDilationPushforward EuclideanBallVolume
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower RealPowerContinuity RealPowerHalfNatural
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  EulerGamma EulerGammaOne EulerGammaHalfParameters UnitBallGammaVolume
  CircularUnitCircleLength GaussianProductIntegrand GammaGaussianProductIntegral.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureScaleIntegral
  PartialFunctionUP PartialFunctionPrecomposition SummableRealFunctionUP
  SummableRealArithmetic MeasureIntegralGraphEquivalence
  MeasurePushforward InjectivePushforwardIntegral.
From OpenAI2026aer Require Import GaussianKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

(** Source for [aer_contact_transport]: blueprint eq:ct:conv:partition.
    Integral transport in real coordinates along an injection. *)
Lemma aer_contact_transport (R : realType) (X Y : choiceType)
    (mu : set X -> \bar R) (u : X -> Y) (f : Y -> R) (a : R) :
    is_measure mu -> injective u ->
    is_measure_integral (measure_pushforward u mu) (real_total_integrand f) a%:E ->
    is_measure_integral mu (real_total_integrand (fun x => f (u x))) a%:E.
Proof.
move=> hm inj h.
have pre := (@injective_pushforward_integral_iff R X Y mu hm u _ inj _).2 h.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ pre)=> x y.
change (partial_function_graph (real_total_integrand f) (u x) y <->
  partial_function_graph (real_total_integrand (fun t => f (u t))) x y).
by rewrite !real_total_integrand_graph.
Qed.

Section Mass.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation G := (@aer_gaussian R V 0).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation gamma := (euler_gamma_half R).
Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation N := (@inner_norm R _ _ hB).

(** Source for [aer_contact_gamma]: blueprint ct:new-kernels.
    The volume of the Euclidean disc gives both pi and
    the square of the Gamma value at one half. *)
Lemma aer_contact_gamma : gamma ^+ 2 = pi.
Proof.
have eq (x : R) (h : 0 < x) : x = 1 -> x * euler_gamma h = 1.
  by move=> e; subst x; rewrite euler_gamma_one mulr1.
have two : (2:R)/2 = 1 by rewrite divff ?pnatr_eq0.
have vol := @euclidean_unit_ball_gamma_volume_product R 2 isT.
by rewrite (@circular_half_period_planar_volume R)
  (@eq _ (@positive_dimension_half R 2 isT) two) divr1 in vol.
Qed.

Let f (x : X) := E (-(N x)^+2).

(** Source for [aer_contact_unscaled_mass]: blueprint ct:new-kernels.
    In the Gaussian product integral of Federer (1969),
    3.2.13, each exponent parameter is one half. *)
Lemma aer_contact_unscaled_mass :
    is_measure_integral M (real_total_integrand f) (gamma^+n)%:E.
Proof.
have h := @gamma_gaussian_product_integral R n
  (fun _ => 1/2) (fun _ => positive_real_half R).
have eq : gaussian_product_integrand (fun _ : 'I_n => (1:R)/2) = f.
  apply: funext=> x.
  have e : (2:R)*(1/2)-1 = 0 by field.
  rewrite /gaussian_product_integrand /gaussian_angular_integrand.
  under eq_bigr do rewrite e real_power_zero_exponent.
  by rewrite prodr_const card_ord expr1n mulr1.
by rewrite eq prodr_const card_ord in h.
Qed.

Variable s : R.
Hypothesis sp : 0 < s.
Let r := Num.sqrt (2:R).
Let d := s * r.
Let gp : 0 < gamma := euler_gamma_positive (positive_real_half R).
Local Lemma rp : 0 < r.
Proof. by rewrite /r sqrtr_gt0 ltr0n. Qed.
Let dp : 0 < d := mulr_gt0 sp rp.
Let c := pow (2*pi) (-(n%:R/2)) * (s^+n)^-1.

Local Lemma normalisation : c * (d^+n * gamma^+n) = 1.
Proof.
have pi0 : 0 < 2*pi by rewrite -aer_contact_gamma mulr_gt0 ?ltr0n ?exprn_gt0.
have eq : Num.sqrt (2*pi) = r * gamma.
  by rewrite -aer_contact_gamma (@sqrtrM R _ _ (ler0n R 2))
    sqrtr_sqr (gtr0_norm gp).
have mass : (r*gamma)^+n * s^+n = d^+n * gamma^+n.
  rewrite /d !exprMn; ring.
rewrite /c (real_power_negative_exponent _ pi0) (real_power_half_natural _ pi0)
  eq -invfM mass.
apply: mulVf; exact (lt0r_neq0 (mulr_gt0 (exprn_gt0 n dp) (exprn_gt0 n gp))).
Qed.

Local Lemma scaled x : c * f (d^-1 *: x) = G s n x.
Proof.
have ip : 0 < d^-1 by rewrite invr_gt0.
have eq : (d^-1 * N x)^+2 = (N x/s)^+2/2.
  rewrite !exprMn !exprVn /d exprMn /r sqr_sqrtr ?ler0n //.
  by rewrite invfM; ring.
by rewrite /aer_gaussian inner_metric_distanceE sub0r inner_normN /f
  inner_normZ (gtr0_norm ip) eq.
Qed.

(** Source for [aer_contact_gaussian_mass]: blueprint ct:new-kernels.
    Apply inverse dilation by s times the square root of two. *)
Theorem aer_contact_gaussian_mass :
    is_measure_integral M (real_total_integrand (G s n)) 1%:E.
Proof.
have h := @measure_scale_integral R X M hm (d^+n) (exprn_gt0 n dp)
  _ _ aer_contact_unscaled_mass.
rewrite -(@euclidean_inverse_dilation_pushforward R n d dp) -EFinM in h.
have ip : 0 < d^-1 by rewrite invr_gt0.
have h' := @aer_contact_transport R X X M (fun x => d^-1 *: x)
  f _ hm (scalerI (lt0r_neq0 ip)) h.
have hc := @real_total_integral_scale R X M hm _ _ c h'.
have eq : (fun x : X => c * f (d^-1 *: x)) = G s n.
  by apply: funext=> x; exact: scaled.
by rewrite eq normalisation in hc.
Qed.

(** Source for [aer_contact_translated_mass]: blueprint eq:ct:conv:partition.
    Translation preserves Lebesgue measure and the kernel
    is even. *)
Theorem aer_contact_translated_mass x :
    is_measure_integral M (real_total_integrand (fun y => G s n (x-y))) 1%:E.
Proof.
have eq : (fun y => G s n (x-y)) =
    (fun y => G s n (euclidean_translation (-x) y)).
  apply: funext=> y.
  by rewrite /aer_gaussian !inner_metric_distanceE !sub0r !inner_normN
    /euclidean_translation -[x-y]opprK opprB [y-x]addrC inner_normN.
rewrite eq.
apply: (@aer_contact_transport R X X M _ (G s n) _ hm).
- move=> y z h; have h' := congr1 (fun t => x+t) h.
  by rewrite /= /euclidean_translation !addrA !addrN !add0r in h'.
- rewrite euclidean_lebesgue_translation_pushforward.
  exact aer_contact_gaussian_mass.
Qed.
End Mass.
