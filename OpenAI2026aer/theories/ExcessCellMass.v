(** OpenAI (2026), Lemma 5.2.
    The local mass bound for the scalar estimate. *)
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
  ContactBad ContactThreshold ExcessCellCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessCellMass.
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
Variables (l : R) (mu : set X -> \bar R) (x : X).
Hypotheses (lp : 0 < l) (fm : @aer_contact_finite_measure R V mu).
Local Notation avg := (@aer_contact_average R n (G l)).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation ball := (@metric_closed_ball R V).
Variables (s T F : R).
Local Notation delta := (E (-(F^+2))).
Local Notation tol := (E (-(F^+2/2))).
Local Notation h := (s/(40*T)).

(** Source for [aer_excess_cell_mass]: blueprint eq:ex:maximiser-bounds.
    Every twentyfold enlargement is paid for by a single
    Gaussian at the centre of the path. *)
Theorem aer_excess_cell_mass :
    0 < s -> 1 <= T ->
    B^-1 * (80*T^+2)^+n * delta <= tol ->
    avg mu (x,2*T*s) <= delta ->
    forall z, mdist x z <= T*s -> (mu (ball z (20*h)%R) <= (tol*h^+n)%:E)%E.
Proof.
move=> sp t1 cost high z near.
have [hp _ small ts eqn] := @aer_excess_cell_radius R T s sp t1.
have sub : ball z (20*h) `<=` ball x (2*T*s).
  move=> y sy; apply: (le_trans (metric_triangle x z y)).
  apply: (le_trans (lerD near (le_trans sy small))).
  by nra.
apply: (le_trans (measure_mono (aer_contact_is_measure fm) sub)).
have bp := @aer_contact_ball_constant_pos R n.
have rp := mulr_gt0 (mulr_gt0 (ltac:(by rewrite ltr0n) : (0:R) < 2)
  (lt_le_trans ltr01 t1)) sp.
have mass := @aer_contact_ball_mass R n l lp x (2*T*s) rp mu fm.
have hi := le_trans mass (ler_wpM2l (ltW (exprn_gt0 n rp)) high).
have ip : 0 <= B^-1 by rewrite invr_ge0 (ltW bp).
have le := ler_wpM2l ip hi.
rewrite [leLHS]mulrA (mulVf (lt0r_neq0 bp)) mul1r [in leRHS]eqn exprMn in le.
rewrite -(@aer_contact_finite_value R V mu fm (ball x (2*T*s))) lee_fin.
apply: (le_trans le).
have same : B^-1 * ((80*T^+2)^+n*h^+n*delta) =
    (B^-1 * (80*T^+2)^+n * delta)*h^+n by ring.
rewrite same; exact (ler_wpM2r (ltW (exprn_gt0 n hp)) cost).
Qed.
End ExcessCellMass.
