(** Allard (1972), proof of 6.4, pp. 458–459.
    On an open set whose closure is compact in U, use 2.7(2)
    to select centres satisfying the first-variation ratio
    bound. The radius D stays fixed as the centres approach a. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls MeasureUP MeasureBasic MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP
  TopologicalBorel BorelRegularFiniteRestriction BorelRegularRestriction
  MeasureSupport MetricSetSeparationInfimum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardFirstVariationFunctional AllardCompactnessStatement
  AllardLocalWeightRegularity AllardMeasuresUP AllardMeasures AllardRadonMeasures AllardWeakTopology
  AllardExtendedLimits AllardLocalWeightWeakBounds AllardBesicovitchMeasures
  AllardWeakDensityCentres.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessCentres.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation C := (@metric_closed_ball R X).
Variables (U W K : set X) (M : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Local Notation mu v := (@local_varifold_weight R n k U v).
Local Notation eta v := (@allard_local_total_first_variation R n k U v).
Local Notation mu_ := (fun i => mu (V_ i)).
Local Notation eta_ := (fun i => eta (V_ i)).
Local Notation rho i := (measure_restrict (mu_ i) W).
Local Notation sigma i := (measure_restrict (eta_ i) W).

Theorem allard_6_4_ratio_centres :
  open U -> open W -> compact K -> K `<=` U -> W `<=` interior K ->
  (forall i, allard_local_varifold (V_ i)) -> allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (forall i, (eta_ i W <= M%:E)%E) ->
  measure_almost_everywhere_on (mu V) W [set a | exists2 p : nat, (0 < p)%N &
    forall D, 0 < D -> C a (2*D) `<=` W -> forall N e, 0 < e ->
    exists i y, (N <= i)%N /\ mdist a y < e /\ C y D `<=` W /\
    forall r, 0 < r -> r < D -> (eta_ i (C y r) <= p%:R%:E * mu_ i (C y r))%E].
Proof.
move=> open_U open_W compact_K K_U W_int is_V_ is_V weak variation_bound.
have W_K := subset_trans W_int (@interior_subset X K).
have radon_restriction v : allard_local_varifold v -> is_allard_radon_measure (measure_restrict (mu v) W).
  move=> is_v.
  have measure_v := allard_local_weight_is_measure is_v.
  have [_ radon_cut] := allard_3_1 (allard_local_base_cut_varifold is_v compact_K K_U).
  have finite_K := radon_compact_finite radon_cut compact_K.
  rewrite allard_local_base_cut_weight setIid in finite_K.
  have finite_W := le_lt_trans (measure_mono measure_v W_K) finite_K.
  have measurable_W := allard_local_weight_borel_measurable is_v (open_borel_set open_W).
  constructor.
  - apply: allard_2_6_1_backward; first exact: measure_restrict_is_measure.
    exact: (@borel_regular_finite_measurable_restriction R X (mu v) measure_v
      (allard_local_weight_borel_regular open_U is_v) W measurable_W finite_W).
  - move=> A _; exact: le_lt_trans (measure_mono measure_v (@subIsetl X W A)) finite_W.
have regular_variation i : is_allard_borel_regular_measure (sigma i).
  pose cut := allard_local_base_cut (V_ i) K.
  have is_cut := allard_local_base_cut_varifold (is_V_ i) compact_K K_U.
  have -> : sigma i = measure_restrict (total_first_variation cut) W.
    apply: funext=> A; rewrite /measure_restrict.
    apply: (@allard_local_total_first_variationE R n k U (V_ i) (is_V_ i) K (W `&` A) compact_K K_U).
    by move=> x [Wx _]; exact: W_int x Wx.
  have measure_cut := total_first_variation_is_measure is_cut.
  apply: allard_2_6_1_backward; first exact: measure_restrict_is_measure.
  exact: (@borel_regular_restrict_borel R X _ measure_cut (total_first_variation_borel_regular is_cut)
    W (open_borel_set open_W)).
have [lower _] := @allard_local_weight_weak_bounds R n k U V_ V open_U is_V_ is_V weak.
have open_bounds O : open O -> O `<=` W -> forall b : R,
    (b%:E < measure_restrict (mu V) W O)%E -> \forall i \near \oo, (b%:E < rho i O)%E.
  move=> open_O O_W b strict.
  rewrite (measure_restrict_subset_value _ O_W) in strict.
  have eventually := limn_einf_gt (lt_le_trans strict (lower O open_O)).
  apply: (filterS _ eventually)=> i.
  by rewrite (measure_restrict_subset_value _ O_W).
have variation_small : (limn_einf (fun i => sigma i W) < +oo)%E.
  apply: le_lt_trans _ (ltry M).
  apply: limn_einf_le_frequently=> i; exists i=> //.
  by rewrite /measure_restrict setIid; exact: variation_bound.
have almost := @allard_2_7_2_of_open_bounds R n W (measure_restrict (mu V) W)
  (fun i => rho i) (fun i => sigma i) open_W (radon_restriction _ is_V)
  (fun i => radon_restriction _ (is_V_ i)) regular_variation open_bounds variation_small.
rewrite /measure_restrict setIA setIid in almost.
apply: (measure_null_subset (allard_local_weight_is_measure is_V) _ almost)=> a [Wa fail]; split=> //.
move=> [p p0 limit_distance]; apply: fail.
exists p=> // D D0 in_W N e e0.
have [i [y [Ni [near_y [ball_W [_ ratio]]]]]] :=
  @allard_5_4_centres_from_support R n W mu_ eta_ (fun _ => W) a D p
    (fun j => allard_local_weight_is_measure (is_V_ j)) D0 in_W limit_distance N e e0.
by exists i, y.
Qed.

End CompactnessCentres.
