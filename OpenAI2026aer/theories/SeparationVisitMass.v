(** OpenAI (2026), Proposition 4.3. The total mass of a
    node and the mass on every comparison path. *)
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
  ContactBad ContactGaussian ContactTransfer ContactNodeMass ContactGrowth
  ContactMeasure SeparationDepth SeparationFloor SeparationChainMass.
From Federer Require Import RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationVisitMass.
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

Hypotheses (ap : 0 < a) (mt : is_measure tau) (rt : is_radon_measure tau).
Variables (N J T b C : R) (i : nat).
Local Notation F := (@aer_contact_average R n (@aer_contact_gaussian R n l)).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation h := (@aer_separation_mesh R T).
Local Notation pow := (@real_power R).
Local Notation k := (@aer_contact_ball_constant R n).
Local Notation depth := (@aer_separation_depth R N T).
Local Notation rb := (@aer_separation_bottom R b T).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation rho := (r/pow T (4*N)).
Hypotheses (np : 0 <= N) (jp : 0 <= J) (t4 : 40 <= T)
  (size : 16+J*(20*N+7) <= L T) (poly : (L T)^+201 <= b) (bt : b <= T)
  (idx : (i <= depth)%N) (low : rb/T^+2 <= r) (ct : 0 <= C <= T)
  (bound : (mass x r <= (C*r^+n * env (2*i) r)%:E)%E).

(** Source for [aer_separation_visit_mass]: blueprint
    eq:ct:contact-envelope. The pushforward is finite
    since the original measure is restricted to the
    closed ball of radius four times the node radius. *)
Lemma aer_separation_visit_mass :
  [ /\ @aer_contact_finite_measure R V mu,
    fine (mu setT) <= C*r^+n * env (2*i) r &
    0 <= fine (mass x r) <= E (-T)*r^+n*E (2*T) ].
Proof.
have t1 : 1 <= T by move: t4; lra.
have cz := @compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V S.
have [mm [rm total]] := @aer_contact_placed_laws R n x r a rp ap tau mt rt.
have fm := @aer_contact_node_finite R n Z j (place tau) cz cj mm rm.
have eqn : mu setT = mass x r by rewrite /mu /measure_pushforward preimage_setT.
have finite : (fine (mass x r))%:E = mass x r.
  by rewrite -eqn; exact (@aer_contact_finite_value R V mu fm setT).
have index : (2*i <= 2*depth+4)%N :=
  leq_trans (leq_mul (leqnn 2) idx) (leq_addr _ _).
have [base _] := @aer_separation_floor_fixed R T b r (ltac:(by move: t4; lra)) low.
have lower : rb/T^+4 <= r by move: rp base; lra.
have growth := @aer_contact_growth R n N J b T C r (2*i)%N (mass x r)
  np jp t1 size poly bt index lower ct bound.
split=> //.
- by rewrite eqn -lee_fin finite.
apply/andP; split; last by rewrite -lee_fin finite.
by rewrite -eqn; exact (fine_ge0 (measure_nonnegative (aer_contact_is_measure fm) _)).
Qed.

(** Source for [aer_separation_visit_path]: blueprint
    eq:ct:node-hypotheses and eq:ct:cell-density. Only
    the upper bound in the stopping region is used. *)
Theorem aer_separation_visit_path (y : X) (s : R) :
  4*N*n%:R+1 <= J -> 4*n%:R+1 <= J -> 2^+n*2 <= k*C ->
  0 < s ->
  (forall v, s <= v <= rho -> F mu (y,v) <= 2^+n*(2*env ((2*i)%N).+1 v)) ->
  forall z, mdist y z <= T*s -> forall u, h s <= u -> u <= r ->
  (mu (cb z (20*u)%R) <= (C*u^+n*env ((2*i)%N).+2 u)%:E)%E /\
  forall p, cb p (4*u) `<=` (D `&` cb (z-d) (8*u)) ->
    (mass p u <= (C*u^+n*env ((2*i)%N).+2 u)%:E)%E.
Proof.
move=> gain growth norm sp upper.
have [fm total _] := aer_separation_visit_mass.
exact (@aer_separation_chain_mass R n x r a rp tau fm N J T C s (2*i)%N y
  t4 (andP ct).1 gain growth sp norm total upper).
Qed.
End SeparationVisitMass.
