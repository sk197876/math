(** OpenAI (2026), Proposition 4.3. The mass bound
    on all the balls joining a parent to a child. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace ContactPlacement.

From OpenAI2026aer Require Import ContactPlacementTests ContactChartBalls
  InwardSignedWeight GaussianKernel GaussianCutoff GaussianProbes ContactBorelSource ContactThreshold
  SeparationTranslation SeparationCellMass SeparationEnvelope SeparationMesh
  ContactBad ContactGaussian ContactTransfer.
From Federer Require Import RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationChainMass.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation B := [the metricType R of (@metric_subset R V D)].
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation centre := (@aer_contact_midpoint R n l).
Local Notation measure := (set X -> \bar R).
Local Notation compact_measure := (set Z -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).

Hypothesis rp : 0 < r.
Variable tau : measure.
Local Notation mu := (measure_pushforward j (place tau)).
Local Notation cb := (@metric_closed_ball R V).
Local Notation mass p u := ((a%:E * tau (cb p (4*u)%R))%E).
Hypothesis fm : @aer_contact_finite_measure R V mu.

(** Source for [aer_separation_chain_comparison]: blueprint
    ct:new-matching and eq:ct:cell-density. A ball in the
    chain is contained in the parent and in the eightfold
    enlargement about the child. *)
Lemma aer_separation_chain_comparison (z p : X) (u : R) :
  0 < u -> cb p (4*u) `<=` (D `&` cb (z-d) (8*u)) ->
  (mass p u <= mu (cb z (20*u)%R))%E.
Proof.
move=> up inside.
have sub : cb p (4*u) `<=` D by move=> y hy; exact (inside y hy).1.
have eqn := @aer_contact_placed_closed_ball R n x r a tau rp (p+d) (4*u).
rewrite addrK (setIidr sub) in eqn.
rewrite -eqn; apply: (measure_mono (aer_contact_is_measure fm))=> y hy.
have near : cb p (4*u) (y-d).
  by rewrite /metric_closed_ball /= -(@aer_contact_shift_distance R n p (y-d) d)
    subrK; exact hy.
have le := (inside _ near).2.
change (is_true (mdist (z-d) (y-d) <= 8*u)) in le.
rewrite aer_contact_shift_distance in le.
by apply: (le_trans le); rewrite (ler_pM2r up) ler_nat.
Qed.

Variables (N J T C s : R) (i : nat) (y : X).
Local Notation F := (@aer_contact_average R n (@aer_contact_gaussian R n l)).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation h := (@aer_separation_mesh R T s).
Local Notation pow := (@real_power R).
Local Notation k := (@aer_contact_ball_constant R n).

(** Source for [aer_separation_chain_mass]: blueprint
    eq:ct:contact-envelope and eq:ct:node-hypotheses.
    A single estimate suffices along the chain and for
    the enlarged cells used in the scalar estimate. *)
Theorem aer_separation_chain_mass :
  40 <= T -> 0 <= C -> 4*N*n%:R+1 <= J -> 4*n%:R+1 <= J ->
  0 < s -> 2^+n*2 <= k*C ->
  fine (mu setT) <= C*r^+n*env i r ->
  (forall v, s <= v <= r/pow T (4*N) -> F mu (y,v) <= 2^+n*(2*env i.+1 v)) ->
  forall z, mdist y z <= T*s -> forall u, h <= u -> u <= r ->
  (mu (cb z (20*u)%R) <= (C*u^+n*env i.+2 u)%:E)%E /\
  forall p, cb p (4*u) `<=` (D `&` cb (z-d) (8*u)) ->
    (mass p u <= (C*u^+n*env i.+2 u)%:E)%E.
Proof.
move=> high cn gain growth sp norm total upper z near u low ur.
have lp : 0 < l by rewrite /l mulr_gt0.
have tp := lt_le_trans (ltr0n R 40) high.
have up := lt_le_trans (divr_gt0 sp (exprn_gt0 2 tp)) low.
have cap := @aer_separation_cell_mass R n l N J T C r s i mu y
  lp fm high cn gain growth sp norm total upper z u (cb z (20*u)) near low ur
  (fun _ hz => hz).
split=> // p room.
exact (le_trans (aer_separation_chain_comparison up room) cap).
Qed.
End SeparationChainMass.
