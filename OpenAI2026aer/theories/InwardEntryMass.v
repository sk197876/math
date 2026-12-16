(** OpenAI (2026), Proposition 7.4. Converting projected volume to mass of entries of a varifold *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormMetric TangentConeUP EuclideanSubmanifoldUP
  ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace GrassmannDimensionInclusion FiniteCoordinates
  PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelFunctionUP MetricSubsetBackground MeasureSupport MeasureSupportLaws RadonSupport.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardSetVarifold AllardRectifiableStructure AllardIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction.
From Federer Require Import LipschitzUP HausdorffMeasure HausdorffRestrictedLipschitz.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import TypicalPoints CompactSupportWeight.
From mathcomp Require Import lra ring.
From Federer Require Import MeasureSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardEntryMass.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).

Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).
Variables (K : set X) (good : set GB).
Hypotheses (ck : compact K) (ku : K `<=` U).


(** Source for [aer_inward_entry_weight]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. The weight
    of a set of positions with a prescribed property of their
    approximate tangent planes is bounded by the mass of that
    property in the bundle. *)
Lemma aer_inward_entry_weight (A : set X) :
  A `<=` K -> (forall x, A x ->
    exists T, partial_function_graph (tangent mu) x T /\ good (x,T)) ->
  (mu A <= V (inc @^-1` good))%E.
Proof.
move=> ak admissible.
have [C [O [cc cu oo oc ko]]] := aer_compact_interior ou ck ku.
have iv := allard_local_integral_cut ou cc cu integral.
have [t [_ on_plane graph]] := allard_3_5_1_b_pushforward mn (integral_varifold_rectifiable iv).
have mr := (allard_3_1 iv.1).1.
pose bad := (pt @^-1` A) `\` good.
have null : cut C bad = 0%E.
  rewrite graph /measure_pushforward.
  apply: (measure_null_subset mr _ on_plane)=> x [ax out] [P [hx he]].
  have [T [dx accept]] := admissible x ax.
  have inside : interior C x.
    exact (filterS oc (open_nbhs_nbhs (conj oo (ko _ (ak _ ax))))).
  have dt := @aer_cut_tangent_plane R n m U V x T C inside dx.
  have same := partial_function_single_valued dt hx.
  apply: out; change (t x = P) in he.
  by rewrite he -same.
have sub : bad `<=` pt @^-1` C by move=> z [az _]; exact (oc _ (ko _ (ak _ az))).
rewrite (allard_local_base_cut_agreement V sub) in null.
have cover : pos @^-1` A `<=` (inc @^-1` good) `|` (inc @^-1` bad).
  move=> z az; case: (pselect (good (inc z)))=> gz; first by left.
  by right; split.
have high := measure_binary_cover integral.1.1 cover.
change (V (inc @^-1` bad) = 0%E) in null.
by rewrite null adde0 in high.
Qed.

Variable Y : metricType R.
Local Notation H0 := (@hausdorff_measure R Y m).
Variables (F : X -> Y) (M : R).
Hypotheses (stationary : variation U = 0%E) (lip : is_metric_lipschitz_bound K F M).

(** Source for [aer_inward_entry_mass]: blueprint ce:failed
    and ce:weights. Apply Federer (1969), 2.10.11 and
    2.10.19(3), to the full set of acceptable positions. No
    measurable choice of one entry in a fibre is necessary. *)
Theorem aer_inward_entry_mass (B : set Y) :
  (forall y, B y -> exists x T,
    [ /\ K x, measure_support mu x, F x = y,
      partial_function_graph (tangent mu) x T & good (x,T) ]) ->
  (H0 B <= (2*M^+m)%:E * V (inc @^-1` good))%E.
Proof.
move=> pick.
pose A := [set x : X | K x /\ measure_support mu x /\
  exists T, partial_function_graph (tangent mu) x T /\ good (x,T)].
have ak : A `<=` K by move=> x [a _].
have support : A `<=` measure_support mu by move=> x [_ [s _]].
have bound := aer_inward_entry_weight ak (fun x hx => hx.2.2).
have cover : B `<=` (F @` A).
  move=> y by0; have [x [T [kx sx fx dt gt]]] := pick y by0.
  exists x=> //; split=> //; split=> //; by exists T.
have small := aer_compact_support_weight ou integral stationary ck ku ak support.
have upper := le_trans (measure_mono (@hausdorff_measure_is_measure R Y m) cover)
  (@hausdorff_lipschitz_on_bound R X Y K F M m A lip ak).
have nn : (0 <= (2*M^+m)%:E)%E.
  rewrite lee_fin; exact (mulr_ge0 (ler0n R 2) (exprn_ge0 m lip.1)).
apply: (le_trans upper); apply: (le_trans _ (lee_wpmul2l nn (le_trans small bound))).
have half : 2*M^+m*(1/2) = M^+m by rewrite mul1r [2*_]mulrC mulfK ?pnatr_eq0.
by rewrite muleA -EFinM half.
Qed.
End InwardEntryMass.
