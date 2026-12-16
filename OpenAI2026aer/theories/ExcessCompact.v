(** OpenAI (2026), Lemmas 5.1 and 5.2.
    The charge on the compact set of representatives. *)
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
  ContactThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessCompact.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation G := (@aer_contact_gaussian R n).
Local Notation S := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (S l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation background l d :=
  (@aer_localisation_background R n l d (Z l) (j l)).
Section Image.
Variable l : R.
Variable tau : set (Z l) -> \bar R.
Hypotheses (mt : is_measure tau) (rt : is_radon_measure tau).
Local Notation mu := (measure_pushforward (j l) tau).

(** Source for [aer_excess_compact]: blueprint ex:bottom.
    Ambient compact approximation applies to the measure
    carried by the closed cube, including its faces. *)
Theorem aer_excess_compact : is_radon_measure mu /\ mu (~` S l) = 0%E.
Proof.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have fz := radon_compact_finite rt cz.
have id : measure_restrict tau setT = tau.
  by apply: funext=> B; rewrite /measure_restrict setTI.
have [mm [br fm]] := @compact_finite_continuous_pushforward R (Z l) X tau mt
  (radon_borel_regular mt rt) setT (j l) (@metric_hausdorff R X) cz fz cj.
rewrite id in mm br fm.
split; first exact (structure_euclidean_finite_borel_radon mm br fm).
have null : j l @^-1` (~` S l) = set0.
  apply/seteqP; split; last exact: sub0set.
  by move=> z out; exfalso; exact (out (set_valP z)).
by rewrite /measure_pushforward null (measure_empty mt).
Qed.
End Image.

(** Source for [aer_excess_top]: blueprint eq:ex:threshold-control.
    This includes the upper endpoint and all scales up
    to twice that endpoint. *)
Theorem aer_excess_top :
    exists M : R, 0 < M /\
    forall (l : R) (tau : set (Z l) -> \bar R),
    is_measure tau -> is_radon_measure tau ->
    forall rho d a : R, 0 < rho -> (tau setT <= d%:E)%E ->
      (rho^+n)^-1*M*d < a ->
      forall x s, rho <= s <= l ->
      @aer_contact_average R n (G l) (measure_pushforward (j l) tau) (x,s) < a.
Proof.
have [M [mp bound]] := @aer_contact_uniform_average R n.
exists M; split=> // l tau mt rt rho d a rp budget small x s /andP[rs sl].
pose mu := measure_pushforward (j l) tau.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have fm := @aer_contact_node_finite R n (Z l) (j l) tau cz cj mt rt.
have mass : fine (mu setT) <= d.
  rewrite -lee_fin (@aer_contact_finite_value R V mu fm setT)
    /mu /measure_pushforward preimage_setT; exact budget.
have nm := fine_ge0 (measure_nonnegative (aer_contact_is_measure fm) setT).
have sp := lt_le_trans rp rs.
apply: (le_lt_trans (bound l s mu x sp sl fm)).
apply: (le_lt_trans _ small).
apply: (ler_pM _ nm _ mass).
- apply: mulr_ge0 (ltW mp); by rewrite invr_ge0 exprn_ge0 ?ltW.
apply: (ler_wpM2r (ltW mp)).
rewrite (lef_pV2 (exprn_gt0 n sp) (exprn_gt0 n rp)).
exact (lerXn2r n (ltW rp) (ltW sp) rs).
Qed.
End ExcessCompact.
