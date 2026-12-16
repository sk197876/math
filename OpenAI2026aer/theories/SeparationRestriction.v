(** OpenAI (2026), Proposition 4.3. The two open
    restrictions over a ball at the last scale. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity NormMetric
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionPrecomposition
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureIntegralUP ExtendedRealOrderTopology MeasureRestriction
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground
  MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP NonnegativeSum NonnegativeSumSupport
  MeasureApproximateTangentUP MeasureApproximateJacobian EuclideanLinearJacobian
  MetricDensities RectifiableSetUP MeasureRectifiableSubset EuclideanDistributionMeasureContext
  AdmissibleDeformationRectifiableLocal ClassOneDomainNullImage.
From Allard Require Import AllardGrassmann AllardLocalFirstVariation AllardVarifolds AllardLocalVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSum AllardRectifiableSeries AllardRectifiableDensity
  AllardRectifiableTangent AllardIntegralDensity AllardLocalVarifoldRestriction
  AllardLocalIntegralCut AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalVarifoldOpenRestriction AllardRadialSmoothLocalisation AllardImageVarifoldMaps.
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable NonnegativeSumRestriction.
From OpenAI2026aer Require Import DensityCount FibreEntries DensityEntries ConfigurationFibre ListMatching OpenTube
  ProjectionMass NormalList SeparationGroups.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationRestriction.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Variable p : X -> X.

Variables (k Q : nat) (a : 'I_Q -> R_n R k) (g : 'I_Q -> bool) (t : R).
Local Notation hA := (@euclidean_inner_productP R k).
Local Notation Y := (inner_metric_space hA).
Local Notation region := (@aer_group_region R k Q a g t).
Variables (B : set X) (z : X -> Y).
Local Notation K := (U `&` measure_support mu).
Hypotheses (tp : 0 < t) (sep : @aer_separated_groups R k Q a g t)
  (ou : open U) (ob : open B)
  (cp : forall x, U x -> {for x, continuous p})
  (cz : forall x, U x -> {for x, continuous z}).

(** Source for [aer_group_domain]: blueprint ct:separated,
    after eq:ct:bottom-sup. Include the restriction to the
    open set on the base. *)
Definition aer_group_domain (b : bool) : set X :=
  [set x | U x /\ B (p x) /\ region b (z x)].
Local Notation O := aer_group_domain.
Local Notation Vo b := (@allard_local_open_restrict R n m U (O b) V).
Local Notation nuo b := (@local_varifold_weight R n m (O b) (Vo b)).

(** Source for [aer_group_open]: blueprint ct:separated,
    after eq:ct:bottom-sup. Continuity of the two projections
    on the ambient domain suffices. *)
Lemma aer_group_open b : open (O b).
Proof.
rewrite openE=> x [ux [bx zx]].
have nu := open_nbhs_nbhs (conj ou ux).
have np : nbhs x (p @^-1` B) := @cp x ux _ (open_nbhs_nbhs (conj ob bx)).
have no := @aer_group_region_open R k Q a g t b.
have nz : nbhs x (z @^-1` region b) := @cz x ux _ (open_nbhs_nbhs (conj no zx)).
by apply: filterI nu _; exact (filterI np nz).
Qed.

(** Source for [aer_group_stationary]: blueprint ct:separated,
    after eq:ct:bottom-sup. Allard's restriction formula gives
    stationarity directly on each open domain. *)
Theorem aer_group_stationary b :
  is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  is_local_integral_varifold (Vo b) /\
  @allard_local_total_first_variation R n m (O b) (Vo b) (O b) = 0%E.
Proof.
exact (@aer_open_integral_stationary R n m U (O b) V
  (fun x ox => ox.1) (@aer_group_open b)).
Qed.

Variable qp : (0 < Q)%N.
Hypothesis small : forall x, K x -> B (p x) -> aer_list_distance qp a (z x) <= t.

(** Source for [aer_group_cover]: blueprint eq:ct:bottom-sup.
    On the support the two disjoint domains cover the whole
    inverse image of the base ball. *)
Lemma aer_group_cover x b :
  K x -> B (p x) -> (O b x <-> ~ O (~~ b) x).
Proof.
move=> kx bx; split.
- move=> [_ [_ left]] [_ [_ right]].
  have eqn := @aer_group_disjoint R k Q a g t tp sep b (~~ b) (z x) left right.
  by move: eqn; case: b left right.
move=> outside; split; first exact kx.1.
split=> //.
have [i [eqn _]] := aer_list_nearest qp a (z x).
have le := @small x kx bx; rewrite eqn in le.
have inside c := @aer_group_near R k Q a g t tp sep c (z x) i le.
case: (boolP (g i == b))=> [/eqP eq|other]; first exact ((inside b).2 eq).
exfalso; apply: outside; split; first exact kx.1.
split=> //; apply: (inside (~~ b)).2.
by move: other; case: b; case: (g i).
Qed.

(** Source for [aer_group_proper]: blueprint ct:separated,
    before eq:ct:group-budget. Above a compact subset of the
    base remove the other open group from the compact support.
    The gap thus gives properness for all tests on the base. *)
Theorem aer_group_proper b (S : set X) :
  allard_local_varifold V -> @aer_proper_on_support R n m U V p S ->
  @aer_proper_on_support R n m (O b) (Vo b) p (S `&` B).
Proof.
move=> var proper C cc cs.
have full := proper C cc (fun y cy => (cs y cy).1).
have eqn : (O b `&` measure_support (nuo b)) `&` (p @^-1` C) =
    (K `&` (p @^-1` C)) `&` ~` O (~~ b).
  apply/seteqP; split=> x.
  - move=> [[ox sx] cx].
    have ss := (@aer_open_support R n m U (O b) V (@aer_group_open b) var x ox).1 sx.
    have kx : K x := conj ox.1 ss.
    exact (conj (conj kx cx) ((@aer_group_cover x b kx (cs _ cx).2).1 ox)).
  move=> [[kx cx] out].
  have ox := (@aer_group_cover x b kx (cs _ cx).2).2 out.
  split=> //; split=> //.
  exact ((@aer_open_support R n m U (O b) V (@aer_group_open b) var x ox).2 kx.2).
rewrite eqn; exact (compact_closedI full (open_closedC (@aer_group_open (~~ b)))).
Qed.
End SeparationRestriction.
