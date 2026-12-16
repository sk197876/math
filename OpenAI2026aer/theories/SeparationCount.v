(** OpenAI (2026), Proposition 4.3. Reference counts
    for the two stationary restrictions. *)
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
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSum AllardRectifiableSeries AllardRectifiableDensity
  AllardRectifiableTangent AllardIntegralDensity AllardLocalVarifoldRestriction
  AllardLocalIntegralCut AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalVarifoldOpenRestriction AllardRadialSmoothLocalisation AllardImageVarifoldMaps.
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable NonnegativeSumRestriction.
From OpenAI2026aer Require Import DensityCount FibreEntries DensityEntries ConfigurationFibre ListMatching OpenTube OpenFibreCount
  ProjectionMass NormalList SeparationGroups SeparationRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationCount.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation d := (@upper_metric_density R X m mu).

Variables (k Q : nat) (a : 'I_Q -> R_n R k) (g : 'I_Q -> bool) (t : R).
Local Notation hA := (@euclidean_inner_productP R k).
Local Notation Y := (inner_metric_space hA).
Local Notation region := (@aer_group_region R k Q a g t).
Local Notation size := (@aer_group_count Q g).
Variables (B : set X) (z : X -> Y).
Local Notation K := (U `&` measure_support mu).
Hypotheses (tp : 0 < t) (sep : @aer_separated_groups R k Q a g t)
  (ou : open U) (ob : open B)
  (cp : forall x, U x -> {for x, continuous p})
  (cz : forall x, U x -> {for x, continuous z}).
Local Notation O := (@aer_group_domain R n U p k Q a g t B z).
Local Notation Vo b := (@allard_local_open_restrict R n m U (O b) V).
Local Notation count b := (@aer_density_count R n m (O b) (Vo b) p D).
Local Notation W := (@aer_counted_points R n m U V D).
Local Notation fibre y := ([set x | p x = y] `&` W).
Local Notation good := (@aer_matching_fibre R n m U V p D k Q z).

(** Source for [aer_group_fibre_count]: blueprint ct:separated,
    before eq:ct:group-budget. A point of a majority fibre
    keeps its whole density in the group containing its height. *)
Theorem aer_group_fibre_count (y : X) (v : 'I_Q -> X) b :
  B y -> aer_fibre_entries (fibre y) d v ->
  aer_matches (fun i => z (v i)) a t -> count b y = ((size b)%:R)%:E.
Proof.
move=> by' entries matchv.
have oo : open (O b) by apply: aer_group_open.
have sub : O b `<=` U by move=> x [ux _].
rewrite (@aer_open_fibre_entries R n m U V p D (O b) oo sub Q y v entries).
rewrite -(@aer_group_matching_count R k Q a g t tp sep (fun i => z (v i)) b matchv).
congr (_%:E); apply: eq_bigr=> i _.
have [pv [uv _]] := aer_entry_in entries i.
have eqn : (v i \in O b) = (z (v i) \in region b).
  apply/idP/idP.
  - by move=> /set_mem [_ [_ h]]; exact (mem_set h).
  move=> /set_mem hi; apply/mem_set; split=> //.
  by rewrite pv.
by rewrite eqn.
Qed.

(** Source for [aer_group_good]: blueprint ct:separated,
    before eq:ct:group-budget. The majority list need only be
    close to the initial one in the matching distance. *)
Lemma aer_group_good (u : 'I_Q -> R_n R k) (e f : R) b :
  aer_matches u a f -> e+f <= t ->
  forall y, B y -> good u e y -> count b y = ((size b)%:R)%:E.
Proof.
move=> close le y by' [_ [v [entries matched]]].
exact (@aer_group_fibre_count y v b by' entries
  (aer_matches_mono (aer_matches_comp matched close) le)).
Qed.

Variable nu : set X -> \bar R.

(** Source for [aer_group_majority]: blueprint ct:separated,
    before eq:ct:group-budget. The same exceptional set works for
    both counts and its measure is taken in the original base. *)
Theorem aer_group_majority (A : set X) (u : 'I_Q -> R_n R k) (e f delta : R) :
  is_measure nu -> A `<=` B ->
  @aer_majority_configuration R n m U V p D k Q z nu A u e delta ->
  aer_matches u a f -> e+f <= t ->
  (nu (A `&` ~` [set y | forall b, count b y = ((size b)%:R)%:E])
    <= delta%:E * nu A)%E.
Proof.
move=> mn sub majority close le.
apply: (le_trans _ majority); apply: (measure_mono mn)=> y [ay fail].
split=> // ok; apply: fail=> b.
exact (@aer_group_good u e f b close le y (sub _ ay) ok).
Qed.
End SeparationCount.
