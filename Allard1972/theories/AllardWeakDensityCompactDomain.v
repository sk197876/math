(** Allard (1972), proof of 5.4, p. 450, on a relatively
    compact open set. Retain the density stratum in each
    weight. Its complement has mass tending to zero, so
    the restricted weights have the open-set lower limit
    required in 2.7(2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricDensities MeasureUP MeasureBasic MeasureSplit MeasureRestriction
  MeasureAlmostUP MeasureRestrictionSupport RadonMeasureUP TopologicalBorel
  BorelRegularRestriction BorelRegularFiniteRestriction ExtendedRealSumUpperBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardFirstVariationFunctional AllardCompactnessStatement
  AllardLocalWeightRegularity AllardMeasuresUP AllardMeasures AllardRadonMeasures AllardWeakTopology
  AllardExtendedLimits AllardLocalWeightWeakBounds AllardWeakDensityRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDensityCompactDomain.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U W K : set X) (d : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight V := (@local_varifold_weight R n k U V).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Local Notation mu := (weight V).
Local Notation mu_ := (fun i => weight (V_ i)).
Local Notation eta_ := (fun i => variation (V_ i)).
Variable G : nat -> set X.
Local Notation good i := (measure_restrict (mu_ i) (G i)).

Local Lemma allard_5_4_restricted_open_bounds :
  (forall i, allard_local_varifold (V_ i)) ->
  (forall O : set X, open O -> (mu O <= limn_einf (fun i => mu_ i O))%E) ->
  limn_esup (fun i => mu_ i (W `\` G i)) = 0%E ->
  forall O : set X, open O -> O `<=` W -> forall c : R,
    (c%:E < measure_restrict mu W O)%E ->
    \forall i \near \oo, (c%:E < good i O)%E.
Proof.
move=> is_V_ lower bad_mass O open_O O_W c strict.
rewrite (measure_restrict_subset_value _ O_W) in strict.
have strict_sum : (c%:E + 0 < mu O)%E by rewrite adde0.
have [b [e [cb [e0 above]]]] := @extended_sum_strict_real_upper_bounds R c%:E 0%E (mu O)
  (ltac:(by rewrite ltey)) (ltac:(by rewrite lt0y)) strict_sum.
have eventually_lower := limn_einf_gt (lt_le_trans above (lower O open_O)).
have eventually_small : \forall i \near \oo, (mu_ i (W `\` G i) < e%:E)%E.
  apply: limn_esup_lt; by rewrite bad_mass.
apply: (filterS2 _ _ eventually_lower eventually_small)=> i large small.
have cover : O `<=` (G i `&` O) `|` (W `\` G i).
  move=> x Ox; case: (pselect (G i x))=> Gx; first by left.
  by right; split; first exact: O_W x Ox.
have bound := measure_binary_cover (allard_local_weight_is_measure (is_V_ i)) cover.
rewrite ltNge; apply/negP=> too_small.
have h := leeD too_small (ltW small).
have sum_bound : (c%:E + e%:E <= (b+e)%:E)%E.
  by rewrite -EFinD lee_fin lerD2r; move: cb; rewrite lte_fin=> /ltW.
by move: (lt_le_trans large (le_trans bound (le_trans h sum_bound))); rewrite ltxx.
Qed.

Theorem allard_5_4_of_density_strata_compact_domain :
  open U -> open W -> compact K -> K `<=` U -> W `<=` interior K -> 0 < d ->
  (forall i, allard_local_varifold (V_ i)) -> allard_local_varifold V ->
  (forall i C, compact C -> C `<=` U -> (eta_ i C < +oo)%E) ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (forall i, G i `<=` W /\ measure_measurable (mu_ i) (G i)) ->
  (limn_einf (fun i => eta_ i W) < +oo)%E ->
  limn_esup (fun i => mu_ i (W `\` G i)) = 0%E ->
  (forall i x, G i x -> (d%:E <= lower_metric_density k (mu_ i) x)%E) ->
  measure_almost_everywhere_on mu W [set x | (d%:E <= lower_metric_density k mu x)%E].
Proof.
move=> open_U open_W compact_K K_U W_int d0 is_V_ is_V finite_V_ weak strata
  bounded bad_mass good_density.
have W_K := subset_trans W_int (@interior_subset X K).
have W_U := subset_trans W_K K_U.
have mass_W (Wvar : set L -> \bar R) : allard_local_varifold Wvar -> (weight Wvar W < +oo)%E.
  move=> is_Wvar.
  have [_ radon_cut] := allard_3_1 (allard_local_base_cut_varifold is_Wvar compact_K K_U).
  have h := radon_compact_finite radon_cut compact_K.
  rewrite allard_local_base_cut_weight setIid in h.
  exact: le_lt_trans (measure_mono (allard_local_weight_is_measure is_Wvar) W_K) h.
have make_radon (Wvar : set L -> \bar R) A : allard_local_varifold Wvar ->
    A `<=` W -> measure_measurable (weight Wvar) A ->
    is_allard_radon_measure (measure_restrict (weight Wvar) A).
  move=> is_Wvar A_W meas_A.
  have measure_mu := allard_local_weight_is_measure is_Wvar.
  have finite_A := le_lt_trans (measure_mono measure_mu A_W) (mass_W Wvar is_Wvar).
  constructor.
  - apply: allard_2_6_1_backward; first exact: measure_restrict_is_measure.
    exact: (@borel_regular_finite_measurable_restriction R X (weight Wvar) measure_mu
      (allard_local_weight_borel_regular open_U is_Wvar) A meas_A finite_A).
  - move=> C _.
    exact: le_lt_trans (measure_mono measure_mu (@subIsetl X A C)) finite_A.
have radon_W := @make_radon V W is_V (@subset_refl X W)
  (allard_local_weight_borel_measurable is_V (open_borel_set open_W)).
have radon_G i := @make_radon (V_ i) (G i) (is_V_ i) (strata i).1 (strata i).2.
have radon_eta i : is_allard_borel_regular_measure (measure_restrict (eta_ i) W).
  have is_cut := allard_local_base_cut_varifold (is_V_ i) compact_K K_U.
  have -> : measure_restrict (eta_ i) W =
      measure_restrict (total_first_variation (allard_local_base_cut (V_ i) K)) W.
    apply: funext=> A; rewrite /measure_restrict.
    have inside : W `&` A `<=` interior K by move=> x [Wx _]; exact: W_int x Wx.
    exact: (@allard_local_total_first_variationE R n k U (V_ i) (is_V_ i) K (W `&` A)
      compact_K K_U inside).
  pose sigma := total_first_variation (allard_local_base_cut (V_ i) K).
  have measure_sigma : is_measure sigma := total_first_variation_is_measure is_cut.
  have regular_sigma := @borel_regular_restrict_borel R X sigma measure_sigma
    (total_first_variation_borel_regular is_cut) W (open_borel_set open_W).
  exact: (@allard_2_6_1_backward R X (measure_restrict sigma W)
    (measure_restrict_is_measure measure_sigma W) regular_sigma).
have [lower _] := @allard_local_weight_weak_bounds R n k U V_ V open_U is_V_ is_V weak.
exact: (@allard_5_4_of_restricted_weak_limit R n k U W d V_ V G open_U open_W W_U d0
  is_V_ is_V finite_V_ weak radon_W radon_G radon_eta
  (allard_5_4_restricted_open_bounds is_V_ lower bad_mass) bounded good_density).
Qed.

End WeakDensityCompactDomain.
