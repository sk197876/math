(** OpenAI (2026), Lemma 6.4.
    The Gaussian bound for the projected contact measure. *)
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
  LocalisationAction LocalisationSigned LocalisationVariation ContactBad ContactThreshold.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessMajorant.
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
Let l := (16*1 : R).
Local Notation z0 := (centre l).
Local Notation J := (j l).
Local Notation vol := (@euclidean_unit_ball_volume R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation avg := (@aer_contact_average R n (G l)).

Variables (A : (Z l -> R) -> R) (tau variation : set (Z l) -> \bar R).
Hypotheses (mt : is_measure tau) (rt : is_radon_measure tau)
  (tv : aer_total_variation A variation).
Variable K : R.
Hypotheses (kp : 0 < K) (dom : forall U, (variation U <= K%:E * tau U)%E).
Local Notation mu := (measure_pushforward J tau).
Local Notation P x s := (fun z : Z l => G l (x-J z,s)).

(** Source for [aer_excess_majorant]: blueprint eq:pk:cc:h.
    Test the bound on total variation with the periodised
    Gaussian itself on the compact representative set. *)
Theorem aer_excess_majorant (x : X) (s : R) :
    0 < s -> A (P x s) <= K*avg mu (x,s).
Proof.
move=> sp.
have lp : 0 < l by rewrite /l mulr1 ltr0n.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have tests := @aer_localisation_domination R (Z l) cz A tau K variation tv
  (fun f => @aer_localisation_variation R (Z l) A tau K mt rt variation tv dom f kp).
have ck : continuous (P x s).
  move=> y; exact (@continuous_comp (Z l) X line (fun z => x-J z) (fun u => G l (u,s)) y
    (@continuousB R X (Z l) (fun _ => x) J y (@cst_continuous (Z l) X x y) (@cj y))
    (@aer_contact_gaussian_continuous R n l s lp sp _)).
have abs : (fun y => `|P x s y|) = P x s.
  by apply: funext=> y; rewrite (gtr0_norm (@aer_contact_gaussian_positive R n l _ s lp sp)).
have high := tests (P x s) ck.
rewrite abs in high.
rewrite (@aer_contact_node_average R n (Z l) J tau cz cj mt rt l lp x s sp).
exact (le_trans (ler_norm _) high).
Qed.

(** Source for [aer_excess_contact_reserve]: blueprint ex:new-path.
    The fourth unit pays the mass needed for Lemma 6.4. *)
Lemma aer_excess_contact_reserve (eta d v a b : R) :
    0 < eta -> 0 < d -> v <= d+d* l^+n -> b <= eta*d ->
    (4+l^+n)*eta*d < a ->
    0 < a-eta*v /\ b+eta*d+eta*d <= a-eta*v.
Proof.
move=> ep dp bound low big.
have le := ler_wpM2l (ltW ep) bound.
have id : (4+l^+n)*eta*d = eta*d+eta*d+eta*d+eta*(d+d* l^+n) by ring.
rewrite id in big; have := mulr_gt0 ep dp; split; lra.
Qed.
End ExcessMajorant.
