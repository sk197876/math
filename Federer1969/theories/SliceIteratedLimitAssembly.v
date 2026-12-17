(** Federer (1969), 4.3.5, p. 443: identify the second slice
    with the joint slice from the second ball means. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear ModuleQuotient LinearSubspaceRepresentationUP
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBallVolume RealMetricBackground
  CurrentSpaces CurrentPointEvaluation CurrentFlatNorm FlatCurrentsUP
  FlatCurrentFinite FlatCurrentClosure FlatCurrentSpaces SmoothCompactSet
  CurrentFlatFormSeminormLaws CurrentFlatDualSeminormBasic
  LipschitzUP MetricClosedBalls MapSliceBallForm MapSliceImage MapSliceCurrent MapSliceContinuity
  MapSliceDefinition MapSliceLimitExtension SlicePropertiesFlatSeparable SlicePropertiesFlatSummable
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralComparison MeasureIntegralGraphEquivalence
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  MeasureSubsetConstantIntegral TotalScalarCutoff RealTotalCharacteristicBounds
  RealSubsetIntegralGraph SliceIteratedScalarAverages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_iterated_subset_integral_abs_bound]: the
    signed scalar test estimate in the second mean of Federer
    4.3.5, p. 443, by the integral comparison in 2.4.4(5),
    p. 83, and the subset convention 2.4.10, p. 85. *)
Local Lemma slice_iterated_subset_integral_abs_bound (R : realType)
    (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (A : set X) (f g : X -> R) (a b : R) :
  is_measure_subset_integral mu A (real_total_integrand f) a%:E ->
  is_measure_subset_integral mu A (real_total_integrand g) b%:E ->
  (forall x, A x -> `|f x| <= g x) -> `|a| <= b.
Proof.
move=> hF hG hB.
have hF0 := measure_integral_graph_equivalent
  (@total_scalar_cutoff_integrand_graph R X A f) hF.
have hG0 := measure_integral_graph_equivalent
  (@total_scalar_cutoff_integrand_graph R X A g) hG.
have hNeg := @real_total_integral_scale R X mu hm (total_scalar_cutoff A f)
  a (-1) hF0.
apply/ler_normlP; split.
  rewrite -lee_fin -mulN1r.
  apply: (measure_integral_monotone hm hNeg hG0).
  apply: (real_total_pointwise_order_almost hm)=> x.
  case: (pselect (A x))=> hx.
    rewrite !total_scalar_cutoff_on // mulN1r.
    by move/ler_normlP: (hB x hx)=> [hLower _].
  by rewrite !total_scalar_cutoff_off // mulr0 lexx.
rewrite -lee_fin.
apply: (measure_integral_monotone hm hF0 hG0).
apply: (real_total_pointwise_order_almost hm)=> x.
case: (pselect (A x))=> hx.
  rewrite !total_scalar_cutoff_on //.
  by move/ler_normlP: (hB x hx)=> [_ hUpper].
by rewrite !total_scalar_cutoff_off.
Qed.

Section SliceIteratedLimitAssembly.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N v k : nat.
Local Notation X d := (R_n R d).
Local Notation Norm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation HN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (HN d)).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (Norm N) U x.
Variable K : smooth_compact_set (HN N) U.
Variable g : X N -> X v.
Hypothesis hg : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M v] U g.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation D d := (@current_test_space R h2 N U hU d).
Local Notation test d := (@current_value R h2 N U hU d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatK d := (@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d := (@current_flat_norm R h2 N d U hU K).
Local Notation Ftest := (@current_flat_test_seminorm R h2 N k U hU K).
Local Notation hFtest := (@current_flat_test_is_seminorm R h2 N k U hU K).
Local Notation FS := (@flat_current_space R h2 N k U hU K).
Local Notation NF := (@flat_current_norm R h2 N k U hU K).
Local Notation inc := (@flat_current_inclusion R h2 N k U hU K).
Local Notation nu := (@euclidean_lebesgue_measure R v).
Local Notation hn := (euclidean_lebesgue_is_measure R v).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M v] y r).
Local Notation vol r := (euclidean_unit_ball_volume R v * r ^+ v).
Variable S : C (k + v).
Hypotheses (hSK : FlatK (k + v) S) (hS : flat (k + v) S).
Variable z : X v.
Variable U0 : X v -> FS.
Local Notation Z := (inc (U0 z)).
Local Notation A r := (@map_slice_form_contraction R h2 N v k U hU g hg
  S hS (map_slice_ball_form h2 z r)).
Local Notation Q r := (@map_slice_ball_quotient R h2 N v k U hU g hg S hS z r).
Local Notation dist w := (NF (U0 w - U0 z)).

(** Source for [slice_iterated_value_sub]: evaluation of the
    current difference in the last limit of Federer 4.3.5,
    p. 443, by linearity in 4.1.7, p. 356. *)
Local Lemma slice_iterated_value_sub (P Q0 : C k) (psi : D k) :
  test k (P - Q0) psi = test k P psi - test k Q0 psi.
Proof.
change (current_point_evaluation psi (P - Q0) =
  current_point_evaluation psi P - current_point_evaluation psi Q0).
exact: (linB (hom_linear (current_point_evaluation psi))).
Qed.

Variable E : set (D k).
Hypothesis hE : forall psi e, 0 < e -> exists chi, E chi /\ Ftest (psi - chi) < e.
Hypothesis hForm : forall chi, E chi -> forall r, 0 < r ->
  is_measure_subset_integral nu (B z r)
    (real_total_integrand (fun w => test k (inc (U0 w)) chi)) (test k (A r) chi)%:E.

(** Source for [slice_iterated_fibre_flat_bound]: the difference
    between the normalized contraction and the joint slice is
    bounded by the mean F_K distance on the fibre. This is the
    estimate behind the last limit in Federer 4.3.5, p. 443,
    using the dual flat seminorm of 4.1.12, p. 367. *)
Lemma slice_iterated_fibre_flat_bound r a :
  0 < r ->
  is_measure_subset_integral nu (B z r) (real_total_integrand (fun w => dist w)) a%:E ->
  (FK k (Q r - Z) <= (a / vol r)%:E)%E.
Proof.
move=> hr hA.
have hVol : 0 < vol r.
  by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R v).2.
have hAK : FlatK k (A r).
  exact: (@federer_4_3_1_flat R h2 N v U hU g hg k K S hS
    (map_slice_ball_form h2 z r) (map_slice_ball_form_baire h2 z r) hSK).
have hQK : FlatK k (Q r).
  exact: (@subspace_scale R (C k) (@flat_current_subspace R h2 N k U hU K)
    _ _ hAK).
have hZK : FlatK k Z.
  exact: (subspace_representation_member (@flat_current_space_laws R h2 N k U hU K)).
have hDiff : FlatK k (Q r - Z).
  exact: (@subspace_sub R (C k) (@flat_current_subspace R h2 N k U hU K)
    _ _ hQK hZK).
have [c [_ hC]] := map_slice_flat_norm_value hDiff.
apply: (slice_flat_dense_bound hE hC)=> chi hChi hChi1.
have hI := @hForm chi hChi r hr.
pose u w := test k (inc (U0 w)) chi - test k Z chi.
have hC0 := @measure_nonnegative_constant_subset_integral R [the choiceType of M v]
  nu (B z r).
have hConst : is_measure_subset_integral nu (B z r)
    (real_total_integrand (fun _ => test k Z chi)) (test k Z chi * vol r)%:E.
  have hOne0 : (0 <= (1 : R)%:E)%E by rewrite lee_fin ler01.
  have hOne := hC0 1%:E hn (slice_iterated_ball_measurable z r) hOne0.
  rewrite (@map_slice_ball_volume R v z r (ltW hr)) mul1e in hOne.
  have hOneTot : is_measure_subset_integral nu (B z r)
      (real_total_integrand (fun _ => 1)) (vol r)%:E.
    by rewrite slice_real_total_integrandE.
  have hOne' : is_measure_integral nu
      (real_total_integrand (total_scalar_cutoff (B z r) (fun _ => 1))) (vol r)%:E.
    exact: measure_integral_graph_equivalent (total_scalar_cutoff_integrand_graph _ _) hOneTot.
  have hScale := @real_total_integral_scale R _ nu hn _ _ (test k Z chi) hOne'.
  apply: (@real_subset_integral_total R _ nu _ (fun _ => test k Z chi) _ _ _ _).2 hScale.
    by move=> w hw; rewrite total_scalar_cutoff_on // mulr1.
  by move=> w hw; rewrite total_scalar_cutoff_off // mulr0.
have hI0 := measure_integral_graph_equivalent (total_scalar_cutoff_integrand_graph _ _)
  hI.
have hConst0 := measure_integral_graph_equivalent (total_scalar_cutoff_integrand_graph _ _)
  hConst.
have hSubtract := @real_total_integral_subtract R _ nu hn _ _ _ _ hI0 hConst0.
have hUI : is_measure_subset_integral nu (B z r) (real_total_integrand u)
    (test k (A r) chi - test k Z chi * vol r)%:E.
  apply: (@real_subset_integral_total R _ nu _ u _ _ _ _).2 hSubtract.
    by move=> w hw; rewrite !total_scalar_cutoff_on.
  by move=> w hw; rewrite !total_scalar_cutoff_off // subrr.
have hUB w : B z r w -> `|u w| <= dist w.
  move=> _.
  have hNorm := @flat_current_norm_value R h2 N k U hU K (U0 w - U0 z).
  rewrite (linB (hom_linear inc)) in hNorm.
  rewrite /u -slice_iterated_value_sub.
  apply: (le_trans (current_flat_dual_finite_bound hNorm chi)).
  have hD0 := real_seminorm_nonnegative (@flat_current_norm_is_norm R h2 N k U hU K).1
    (U0 w - U0 z).
  by rewrite -[leRHS]mulr1; exact: (ler_wpM2l hD0 hChi1).
have hSmall := slice_iterated_subset_integral_abs_bound hn hUI hA hUB.
rewrite !slice_iterated_value_sub /map_slice_ball_quotient current_value_scale.
have -> : (vol r)^-1 * test k (A r) chi - test k Z chi =
    (test k (A r) chi - test k Z chi * vol r) / vol r.
  by rewrite mulrBl -[(test k Z chi * vol r) * (vol r)^-1]mulrA
    divff ?gt_eqF // mulr1 [test k (A r) chi / _]mulrC.
rewrite normrM normfV (ger0_norm (ltW hVol)).
have hInv : 0 <= (vol r)^-1 by rewrite invr_ge0; exact: ltW hVol.
exact: (ler_wpM2r hInv hSmall).
Qed.

(** Source for [slice_iterated_fibre_slice]: the last implication
    of Federer 4.3.5, p. 443. Vanishing mean flat distance on the
    second fibre makes the joint slice the actual limit in the
    definition of the iterated slice of 4.3.1, p. 437. *)
Lemma slice_iterated_fibre_slice (J : R -> R) :
  (forall r, 0 < r -> is_measure_subset_integral nu (B z r)
    (real_total_integrand (fun w => dist w)) (J r)%:E) ->
  (forall e, 0 < e -> exists d, 0 < d /\
    forall r, 0 < r -> r < d -> J r / vol r < e) ->
  @map_slice R h2 N v k U hU g hg S hS z = Z.
Proof.
move=> hJ hMd; apply: map_slice_at_eq=> psi e he.
pose b := Ftest psi + 1.
have hb : 0 < b by rewrite /b ltr_wpDl //; exact (real_seminorm_nonnegative hFtest psi).
have hD := hMd (e / b) (divr_gt0 he hb).
have [delta [hDelta hSmall]] := hD.
exists delta; split=> // r hr hR.
have hUp := slice_iterated_fibre_flat_bound hr (hJ r hr).
have hFin : (FK k (Q r - Z) < +oo)%E by exact: le_lt_trans hUp (ltry _).
have [c [hc hC]] := @current_flat_dual_finite_value R h2 N k U hU K
  (test k (Q r - Z)) hFin.
have hC0 : c < e / b.
  apply: le_lt_trans _ (hSmall r hr hR).
  by rewrite -lee_fin -hC; exact: hUp.
rewrite -slice_iterated_value_sub.
have hLe : Ftest psi <= b by rewrite /b lerDl.
have hL := ler_wpM2l hc hLe.
have hErr : c * b < e by rewrite -(ltr_pdivlMr _ _ hb).
exact: (le_lt_trans (current_flat_dual_finite_bound hC psi) (le_lt_trans hL hErr)).
Qed.

End SliceIteratedLimitAssembly.
