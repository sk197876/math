(** OpenAI (2026), proof of Proposition 4.3.
    A uniform upper bound for the periodised Gaussian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  LocalisationSum LocalisationWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Uniform.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation d u := (mdist (0 : X) u).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).
Local Notation E := (@RealExponential.exponential R).
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation v := (@aer_contact_lattice_vector R n).
Local Notation K := (@aer_contact_gaussian R n).
Local Notation F l := (@aer_contact_average R n (K l)).

Local Lemma image (l s : R) (u : X) :
    0 < s -> s <= l -> G s u <= (s^+n)^-1 * G 1 (l^-1 *: u).
Proof.
move=> sp sl; have lp := lt_le_trans sp sl.
have proj : d (l^-1 *: u) = d u / l.
  by rewrite !inner_metric_distanceE !sub0r !inner_normN inner_normZ
    gtr0_norm ?invr_gt0 // mulrC.
have slope : d u / l <= d u / s.
  apply: (ler_wpM2l (mdist_ge0 (0 : X) u)); by rewrite lef_pV2.
have sq := lerXn2r 2 (divr_ge0 (mdist_ge0 (0 : X) u) (ltW lp))
  (divr_ge0 (mdist_ge0 (0 : X) u) (ltW sp)) slope.
have decay : E (-((d u/s)^+2/2)) <= E (-((d u/l)^+2/2)).
  by rewrite real_exponential_order; lra.
have pos : 0 <= Z * (s^+n)^-1.
  have ip : 0 <= (s^+n)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  exact (mulr_ge0 (real_power_nonnegative _ _) ip).
rewrite /aer_gaussian proj expr1n invr1 !mulr1.
apply: (le_trans (ler_wpM2l pos decay)); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_contact_uniform_kernel]: blueprint eq:ct:contact-envelope.
    Rescale the bounding Gaussian to unit period and scale.
    Its maximum is taken over one compact cube. The resulting
    bound holds up to and including the full period. *)
Theorem aer_contact_uniform_kernel :
    exists M : R, 0 < M /\ forall (l s : R) (u : X),
      0 < s -> s <= l -> K l (u,s) <= (s^+n)^-1 * M.
Proof.
have [M [mp bound]] := @aer_localisation_period_bound R n
  (fun x => K 1 (x,1)) (@aer_contact_gaussian_continuous R n 1 1 ltr01 ltr01)
  (@aer_contact_gaussian_periodic R n 1 1 ltr01 ltr01).
exists M; split=> // l s u sp sl.
have lp := lt_le_trans sp sl.
have ip : 0 <= (s^+n)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
apply: (le_trans _ (ler_wpM2l ip (bound (l^-1 *: u)))).
pose f (z : lattice) := G s (u+v l z).
pose g (z : lattice) := G 1 (l^-1 *: u+v 1 z).
have fs := @aer_contact_gaussian_finite R n l u s lp sp.
have gs := @aer_contact_gaussian_finite R n 1 (l^-1 *: u) 1 ltr01 ltr01.
have pf z := ltW (@aer_gaussian_positive R V 0 s n sp (u+v l z)).
have pg z := ltW (@aer_gaussian_positive R V 0 1 n ltr01 (l^-1 *: u+v 1 z)).
have le z : 1*f z <= 0*f z + (s^+n)^-1*g z.
  rewrite mul1r mul0r add0r /g -(@aer_localisation_rescale R n l u z lp).
  exact (@image l s _ sp sl).
have h := @aer_localisation_sum R [the choiceType of lattice] f g _ _ 1 0 _
  pf pg fs gs ler01 (lexx _) ip le.
by rewrite mul1r mul0r add0r in h.
Qed.

(** Source for [aer_contact_uniform_average]: blueprint eq:ct:contact-envelope.
    The estimate requires only the total mass on the node. *)
Theorem aer_contact_uniform_average :
    exists M : R, 0 < M /\
    forall (l s : R) (tau : set X -> \bar R) (x : X),
      0 < s -> s <= l -> @aer_contact_finite_measure R V tau ->
      F l tau (x,s) <= (s^+n)^-1 * M * fine (tau setT).
Proof.
have [M [mp bound]] := aer_contact_uniform_kernel.
exists M; split=> // l s tau x sp sl ft.
have lp := lt_le_trans sp sl.
have mt := aer_contact_is_measure ft.
have avg := @aer_contact_gaussian_integral R n l lp tau x s ft sp.
have hi := @constant_integral R X tau mt (aer_contact_finite ft) ((s^+n)^-1*M).
apply: (@real_total_integral_le R X _ mt _ _ _ _ avg hi)=> y.
exact (bound l s (x-y) sp sl).
Qed.
End Uniform.
