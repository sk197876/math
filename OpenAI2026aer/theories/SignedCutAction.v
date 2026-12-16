(** OpenAI (2026), Lemma 5.3. The signed error in replacing a Gaussian test. *)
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
  LocalisationBackground LocalisationConclusion ContactVisits ContactRoom
  ContactWeight ContactNodeRoom ContactParameters ContactDomain ContactBorel
  TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  MeasurePushforward RadonMeasureUP MeasureSupport DaniellIntegralUP
  CompactSupportFunctionUP RadonBorelRegularity BorelRegularMeasureUP
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import ContactNodeMass ContactUniform
  ContactThreshold MassVariation ContactChart ContactCombination
  ContactMassOrder ContactPlacement ContactPlacementTests ContactChartComponents
  GaussianProbes GaussianCutoff ContactDomination ExcessTranslation
  NearHitMeasure ContactProbability.
From Federer Require Import MonotoneDaniellIntegralUP.
From Federer Require Import RealNormUP Hom FunctionLatticeUP.
From Federer Require Import NormMetricScaleContinuity.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral.

From OpenAI2026aer Require Import InwardSignedWeight NearHitRates ExcessUnitTests.
From Federer Require Import VectorFunctionLattice CompactSupportRieszRepresentation
  CompactSupportFunctionLattice FunctionLatticeSeminormUP DaniellIntegralUP
  CompactDaniellTotalVariation CompactUniformNorm DaniellIntegralNegation DaniellIntegralAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section SignedCutAction.
Variables (R : realType) (X : metricType R).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (@positive_function_lattice R X K).
Local Notation value := (@radon_value R X).
Local Notation measure := (set X -> \bar R).
Variables N H rho P Q D : measure.
Variables q C Q0 c a r h : R.
Local Notation act := (@aer_contact_combination R X N H P Q D q).
Local Notation tau := (@aer_contact_total R X rho P Q).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (md : is_measure D) (rd : is_radon_measure D)
  (far : forall S, (D S <= P S)%E) (qn : 0 <= q)
  (tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho)
  (ap : 0 < a) (rp : 0 <= r) (hn : 0 <= h) (cp : 0 <= C)
  (cq : C <= Q0) (c1 : c <= 1).

(** Source for [aer_signed_error_action]: blueprint
    eq:ct:separated-estimate. The part of the tilt
    having coefficient c is dominated by the whole
    tilt. Thus the bound for a positive error is
    independent of the coefficient of the curvature. *)
Lemma aer_signed_error_action (w : X -> R) :
    pos w -> act C c w <= 2* value tau w.
Proof.
move=> pw.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have pp := radon_value_nonnegative mp pr pw.1 pw.2.
have up := radon_value_nonnegative mq rq pw.1 pw.2.
have dp := radon_value_nonnegative md rd pw.1 pw.2.
have loss := mulr_ge0 cp up.
have cmp := ler_wpM2r dp c1.
have dom := @aer_contact_test_order R X D P md rd mp pr far w pw.
have mass := @aer_contact_mass_variation_order R X N H rho q mn rn mh rh qn tv.
have defect := (@aer_contact_mass_order_tests R X N H rho q
  mn rn mh rh qn mr rr).2 mass w pw.
have high := le_trans (ler_norm _) defect.
rewrite /act (@aer_contact_total_test R X rho P Q mr rr mp pr mq rq w pw).
by lra.
Qed.

(** Source for [aer_signed_cut_action]: blueprint
    eq:ex:threshold-cells. The two tests belong to
    the same space of compactly supported functions. *)
Theorem aer_signed_cut_action (f g w : X -> R) :
  pos f -> K g -> pos w ->
  (forall y, 0 <= f y-r* g y <= h* w y) ->
  a* act Q0 c f <= r*(a* act C c g)+2* h*(a* value tau w).
Proof.
move=> pf kg pw diff.
have vl := @compact_support_vector_lattice R X.
have kr := function_lattice_scale vl.1 rp kg.
pose u := fun y => f y-r* g y.
have ku : K u := vector_function_lattice_difference vl pf.1 kr.
have pu : pos u by split=> // y; exact (andP (diff y)).1.
have cut := aer_signed_error_action pu.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have mt := @aer_contact_total_measure R X rho P Q mr mp mq.
have rt := @aer_contact_total_radon R X rho P Q mr rr mp pr mq rq.
have pay : value tau u <= h* value tau w.
  rewrite -(@radon_value_scale R X tau h w mt rt pw.1).
  exact (monotone_daniell_integral_monotone (radon_value_daniell mt rt) ku
    (function_lattice_scale vl.1 hn pw.1) (fun y => (andP (diff y)).2)).
have eqn (mu : measure) (m : is_measure mu) (r0 : is_radon_measure mu) :
    value mu u = value mu f-r* value mu g.
  have test : f = (fun y => r* g y+u y).
    by apply: funext=> y; rewrite /u; ring.
  rewrite test (@radon_value_add R X mu _ _ m r0 kr ku)
    (@radon_value_scale R X mu r g m r0 kg).
  by ring.
have action : act C c u = act C c f-r* act C c g.
  rewrite /act (eqn _ mn rn) (eqn _ mh rh) (eqn _ mp pr)
    (eqn _ mq rq) (eqn _ md rd); ring.
rewrite action in cut.
have cmp : act Q0 c f <= act C c f.
  rewrite /act.
  by have := ler_wpM2r (radon_value_nonnegative mq rq pf.1 pf.2) cq; lra.
have le : act Q0 c f <= r* act C c g+2*(h* value tau w) by lra.
apply: (le_trans (ler_wpM2l (ltW ap) le)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End SignedCutAction.
