(** OpenAI (2026), Lemma 5.2.
    The Gaussian charge as a function of logarithmic radius. *)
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
  ExcessStripGaussian ExcessLogIntegral.
From Federer Require Import RealDerivativeContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessChargeCurve.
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
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variables (l : R) (mu : set X -> \bar R) (x : X).
Hypotheses (lp : 0 < l) (fm : @aer_contact_finite_measure R V mu).
Local Notation avg := (@aer_contact_average R n (G l)).
Local Notation W := (fun t => E t^+2 * avg mu (x,E t)).

(** Source for [aer_excess_charge_curve]: blueprint eq:ex:future.
    Extend the kernel below a positive radius chosen
    separately at each point. *)
Theorem aer_excess_charge_curve : continuous (W : line -> line).
Proof.
have ce : continuous (E : line -> line).
  move=> t; exact (real_derivative_continuous_at (@aer_excess_exp_derivative R t)).
have cp : continuous (fun t : line => ((x,E t) : Y)).
  apply: topological_pair_continuous; first exact: cst_continuous.
  exact ce.
have c0 : continuous (fun t : line => (avg mu (x,E t) : line)).
  move=> t.
  have [H [ch test]] := @aer_excess_convolution R n l mu lp fm (E (t-1))
    (real_exponential_positive laws _).
  have cv := @continuous_comp line Y line _ H t (cp t) (ch _).
  have first : E (t-1) <= E t by rewrite real_exponential_order; lra.
  move=> U nb.
  have nh : nbhs (H (x,E t)) U by rewrite (test _ _ first).
  have /nbhs_ballP[r rp close] := cv _ nh.
  have pr : 0 < r := rp.
  have ep : 0 < Num.min r 1 by rewrite lt_min pr ltr01.
  apply/nbhs_ballP; exists (Num.min r 1); first exact ep.
  move=> v near.
  change (is_true (`|t-v| < Num.min r 1)) in near.
  rewrite lt_min in near; have [vr v1] := andP near.
  have inside : E (t-1) <= E v.
    by rewrite real_exponential_order; rewrite ltr_norml in v1;
      have [lo hi] := andP v1; lra.
  change (U (avg mu (x,E v))).
  rewrite -(test _ _ inside); exact (close v vr).
have eqn : W = (fun t => E t * E t * avg mu (x,E t)).
  by apply: funext=> t; rewrite expr2.
rewrite eqn; move=> t.
exact (cvgM (cvgM (ce t) (ce t)) (c0 t)).
Qed.
End ExcessChargeCurve.
