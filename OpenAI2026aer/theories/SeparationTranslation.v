(** OpenAI (2026), Proposition 4.3. Weights on the
    translated cells. *)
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

From Federer Require Import TopologicalProductMaps MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace ContactPlacement.

From OpenAI2026aer Require Import ContactPlacementTests ContactChartBalls
  InwardSignedWeight GaussianKernel GaussianCutoff GaussianProbes ContactAction ContactActionAlgebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationTranslation.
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

Local Notation closed := (@metric_closed_ball R V).
Local Notation unshift := (fun z : Z => j z - d).
Local Notation test := (@aer_inward_signed_weight R V).

(** Source for [aer_separation_unshift]: blueprint
    eq:ct:contact-envelope. Translation of a representative
    to the parameter chart is continuous. *)
Lemma aer_separation_unshift : continuous unshift.
Proof.
apply: (@metric_fixed_lipschitz_continuous R Z V _ 1 ler01)=> u v.
by rewrite aer_contact_shift_distance metric_subset_distanceE mul1r.
Qed.

(** Source for [aer_separation_shift_weight]: blueprint
    eq:ct:child-contact-bound. The radius in the Lipschitz
    bound is unchanged. *)
Lemma aer_separation_shift_weight (y : X) h w :
  test y h w -> test (y-d) h (fun u => w (u+d)).
Proof.
move=> [size diff off]; constructor=> //.
- by move=> u v; rewrite -(@aer_contact_shift_distance R n u v d).
by move=> u near; apply: off; rewrite aer_contact_unshift_distance.
Qed.

(** Source for [aer_separation_cell_room]: blueprint
    eq:ct:cell-density. The same enlargement suffices for
    Lemma 2.5 and for the estimate on a child. *)
Lemma aer_separation_cell_room (y z : X) (T s h : R) :
  0 < h -> 20*h <= s -> T*s+s <= r ->
  mdist centre y <= r -> mdist y z <= T*s ->
  [ /\ mdist x (z-d) <= 2*r, mdist centre z + 20*h <= 4*r &
    closed (z-d) (4*h) `<=` D ].
Proof.
move=> hp small room near dist.
have mz := le_trans (metric_triangle centre y z) (lerD near dist).
have rn := le_trans (mdist_ge0 centre y) near.
have ts := le_trans (mdist_ge0 y z) dist.
have zx : mdist x (z-d) <= 2*r by rewrite aer_contact_unshift_centre; lra.
split=> //; first by lra.
move=> u zu; apply: (le_trans (metric_triangle x (z-d) u)).
by apply: (le_trans (lerD zx zu)); lra.
Qed.

Variables (I : (Z -> R) -> R) (A : (X -> R) -> R).
Hypothesis matchI : forall w : X -> line, continuous w -> (forall y, ~ D y -> w y = 0) ->
  I (fun z => w (unshift z)) = a*A w.

(** Source for [aer_separation_pull_weight]: blueprint
    eq:ct:child-contact-bound. Recover the physical action on
    each cell before applying the induction hypothesis. *)
Theorem aer_separation_pull_weight (z : X) (h : R) (w : X -> R) :
  0 < h -> closed (z-d) (4*h) `<=` D -> test z h w ->
  I (fun u => w (j u)) = a*A (fun y => w (y+d)).
Proof.
move=> hp inside wt.
have shift := aer_separation_shift_weight wt.
have [kw _] := aer_inward_signed_compact hp shift.
have off y (out : ~ D y) : w (y+d) = 0.
  apply: (aer_inward_signed_zero shift); rewrite leNgt; apply/negP=> close.
  apply: out; apply: inside; change (is_true (mdist (z-d) y <= 4*h)).
  by lra.
have eqn := @matchI (fun y => w (y+d)) kw.1 off.
have same : (fun z : Z => w (unshift z + d)) = (fun z : Z => w (j z)).
  by apply: funext=> u; rewrite subrK.
by rewrite same in eqn.
Qed.
End SeparationTranslation.
