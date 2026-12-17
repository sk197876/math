(** Federer (1969), 4.3.5, p. 442: the first ball average converges
    to the contraction of the first slice. Pairing with a compact
    top-degree test in the second target identifies its density
    integral on the corresponding section. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations AlternatingForms EuclideanInnerProduct EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanLebesgueDimensions EuclideanBallVolume
  CurrentSpaces CurrentPointEvaluation CurrentDegreeTransport
  CurrentFlatNorm CurrentFlatSequenceLimitUP CurrentFlatSequenceLimits
  CurrentWeakSequenceLimit FlatCurrentsUP FlatCurrentFinite FlatCurrentClosure SmoothCompactSet
  LipschitzUP ModuleQuotient CurrentCoefficientNorms
  MapSliceBallForm MapSliceImage MapSliceTopAction MapSliceCurrent
  MapSliceDefinition MapSliceContinuity MapSliceLimitExtension
  SlicePropertiesIntegral SlicePropertiesImageApproximation SliceRectifiableTestBaire
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MetricClosedBalls
  RealSubsetIntegralGraph SummableRealFunctionUP BaireRealAlgebra
  ExtendedRealReciprocalBounds RealLatticeTruncationLimits NormSequenceLimitUnique
  SliceIteratedProductForm SliceIteratedCutoffForms SliceIteratedTopTests
  SliceIteratedLinearContraction SliceIteratedGraphContraction
  SliceIteratedScalarAverages SliceIteratedHorizontalFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_iterated_reciprocal_tail]: the radii of the
    first mean on p. 442 of Federer 4.3.5 can be sampled at 1/(i+1)
    when identifying the two previously established limits. *)
Local Lemma slice_iterated_reciprocal_tail (R : realType) (e : R) :
  0 < e -> exists I, forall i, (I <= i)%N -> ((i.+1%:R : R)^-1 < e).
Proof.
move=> he; have [I hI] := positive_reciprocal_nat_small he.
exists I=> i hi; apply: le_lt_trans _ hI.
exact: (@positive_reciprocal_nat_antitone R I i hi).
Qed.

(** Source for [slice_iterated_contraction_scale]: scalar linearity
    of the contraction used for the normalization alpha(n) rho^n,
    Federer 4.3.5, p. 442, by 4.3.1, p. 436. Supporting lemma. *)
Local Lemma slice_iterated_contraction_scale (R : realType)
    (h2 : (1 + 1 : R) != 0) N d j (U : set (R_n R N))
    (hU : forall x, U x ->
      norm_domain_interior (inner_norm (@euclidean_inner_productP R N)) U x) :
  let X := R_n R N in
  let Y := R_n R d in
  let XN := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R N)) in
  let YN := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d)) in
  forall (f : X -> Y) (hf : @is_locally_metric_lipschitz R
    [the metricType R of XN] [the metricType R of YN] U f)
    (c : R) (T : @current_space R h2 N U hU (j + d))
    (hT : @is_flat_current R h2 N (j + d) U hU T)
    (hC : @is_flat_current R h2 N (j + d) U hU (c *: T))
    (phi : Y -> A_m Y R^o d),
    is_map_slice_bounded_baire_form h2 phi ->
    @map_slice_form_contraction R h2 N d j U hU f hf (c *: T) hC phi =
    c *: @map_slice_form_contraction R h2 N d j U hU f hf T hT phi.
Proof.
move=> X Y XN YN f hf c T hT hC phi hPhi.
have hF : @is_flat_current R h2 N (j + d) U hU ((c - 1) *: T + T).
  by rewrite scalerBl scale1r subrK.
have hLin := @map_slice_form_contraction_linear_current R h2 N d j U hU f hf
  (c - 1) T T hT hT hF phi hPhi.
move: hF hLin; rewrite !scalerBl !scale1r !subrK=> hF hLin.
by rewrite (Prop_irrelevance hC hF).
Qed.

Section SliceIteratedHorizontalTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n v k : nat.
Local Notation X d := (R_n R d).
Local Notation Norm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation HN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (HN d)).
Local Notation Full d := (fun _ : X d => True).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (Norm d) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (Norm N) U x.
Variable K : smooth_compact_set (HN N) U.
Variables (f : X N -> X n) (g : X N -> X v) (h : X N -> X (n + v)).
Hypotheses (hf : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M n] U f)
  (hg : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M v] U g)
  (hh : @is_locally_metric_lipschitz R [the metricType R of M N] [the metricType R of M (n + v)] U h).
Hypotheses (hFirst : forall x, U x -> @euclidean_first_block R n v (h x) = f x)
  (hLast : forall x, U x -> @euclidean_last_block R n v (h x) = g x).

Local Notation m := (n + v)%N.
Local Notation p := (@euclidean_first_block R n v).
Local Notation q := (@euclidean_last_block R n v).
Local Notation join := (@euclidean_block_join R n v).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation S d := (@current_test_space R h2 N U hU d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatK d := (@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d := (@current_flat_norm R h2 N d U hU K).
Local Notation test d := (@current_value R h2 N U hU d).
Local Notation Ctr d j s hs T hT :=
  (@map_slice_form_contraction R h2 N d j U hU s hs T hT).
Local Notation Slice d j s hs T hT :=
  (@map_slice R h2 N d j U hU s hs T hT).
Local Notation Quot d j s hs T hT :=
  (@map_slice_ball_quotient R h2 N d j U hU s hs T hT).
Local Notation D d := (@current_test_space R h2 d (Full d) (hFull d) d).
Local Notation tv d := (@current_test_value R h2 d (Full d) (hFull d) d).
Local Notation tr a b := (@current_degree_transport R h2 N U hU a b).
Local Notation Transport T := (tr (k + v + n) (k + m)
  (@slice_iterated_degree n v k) T).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation nu := (@euclidean_lebesgue_measure R v).
Local Notation xi := (@euclidean_lebesgue_measure R m).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M n] y r).

Variable T : C (k + v + n).
Hypotheses (hTK : FlatK (k + v + n) T) (hT : flat (k + v + n) T).
Let TH := Transport T.
Let hTH := map_slice_flat_degree_transport (@slice_iterated_degree n v k) hT.
Local Notation H := (Slice m k h hh TH hTH).
Variable P : X n -> C (k + v).
Hypothesis hPK : forall y, FlatK (k + v) (P y).
Local Notation hP y := (ex_intro (fun K0 => @is_flat_current_supported_in R h2
  N (k + v) U hU K0 (P y)) K (hPK y)).
Hypothesis hLimP : measure_almost_everywhere mu [set y |
  forall e, 0 < e -> exists delta, 0 < delta /\ forall r, 0 < r -> r < delta ->
    (FK (k + v) (P y - Quot n (k + v) f hf T hT y r) < e%:E)%E].

(** Source for [slice_iterated_horizontal_test]: the first-variable
    limit of the rectangular contraction in Federer 4.3.5, p. 442.
    A smooth compact test of the second factor is used to identify
    its top-degree density, by the same Fubini and differentiation
    argument as for the second ball factor. *)
Lemma slice_iterated_horizontal_test (psi : S k) (theta : D v) :
  let b := fun z => slice_iterated_top_form_coefficient (tv v theta z) in
  measure_almost_everywhere mu [set y |
    is_measure_integral nu
      (real_total_integrand (fun z => b z * test k (H (join (y, z))) psi))
      (test k (Ctr v k g hg (P y) (hP y) (tv v theta)) psi)%:E].
Proof.
move=> b.
have [hB hBVal] := slice_iterated_top_test_scalar theta.
pose u w := b (q w) * test k (H w) psi.
have hOne : is_slice_bounded_baire_function (fun _ : X n => 1).
  split; first exact: baire_real_constant.
  by exists 1; split; [exact: ler01 | move=> w; rewrite normr1].
have hBProd := slice_iterated_bounded_baire_block_product hOne hB.
have hB0 : is_slice_bounded_baire_function (fun w : X m => b (q w)).
  by move: hBProd; rewrite (funext (fun w : X m => mul1r (b (q w)))).
have hJointIntegral := @federer_4_3_2_1 R h2 N m k U hU h hh TH hTH
  (fun w => b (q w)) psi hB0.
have hU0 : is_measure_summable xi (real_total_integrand u) by eexists; exact: hJointIntegral.
have [a [ha [hSections hFubini]]] := slice_iterated_horizontal_fubini hU0.
have hD := slice_iterated_scalar_ball_mean_limit ha.
have hAE := measure_almost_everywhere_and hm hLimP
  (measure_almost_everywhere_and hm hSections hD).
apply: (measure_almost_everywhere_mono hm _ hAE)=> y [hy [hSec hMean]].
pose r i := (i.+1%:R : R)^-1.
pose eta i := map_slice_ball_form h2 y (r i).
pose S0 i := Ctr n (k + v) f hf T hT (eta i).
have hS0K i : FlatK (k + v) (S0 i).
  exact: (@federer_4_3_1_flat R h2 N n U hU f hf (k + v) K T hT (eta i)
    (map_slice_ball_form_baire h2 y (r i)) hTK).
pose hS0 i : flat (k + v) (S0 i) := ex_intro _ K (hS0K i).
pose Q0 i := Quot n (k + v) f hf T hT y (r i).
have hQ0K i : FlatK (k + v) (Q0 i).
  exact: (@subspace_scale R (C (k + v))
    (@flat_current_subspace R h2 N (k + v) U hU K) _ _ (hS0K i)).
pose hQ0 i : flat (k + v) (Q0 i) := ex_intro _ K (hQ0K i).
have hQConv e : 0 < e -> exists I, forall i, (I <= i)%N ->
    (FK (k + v) (Q0 i - P y) < e%:E)%E.
  move=> he; have [delta [hDelta hSmall]] := hy e he.
  have [I hTail] := slice_iterated_reciprocal_tail hDelta.
  exists I=> i hi; apply: slice_flat_norm_swap.
  have hPos : 0 < r i by rewrite /r invr_gt0 ltr0n.
  exact: hSmall (r i) hPos (hTail i hi).
pose E i := Ctr v k g hg (Q0 i) (hQ0 i) (tv v theta).
have hZ := slice_rectifiable_test_form_baire theta.
have hConv : @is_current_flat_sequence_limit R h2 N k U hU K E
    (Ctr v k g hg (P y) (hP y) (tv v theta)).
  move=> e he.
  have [I hI] := @federer_4_3_1_flat_continuity R h2 N v k U hU g hg K
    Q0 (P y) hQ0K (hPK y) hQ0 (hP y) (tv v theta) hZ hQConv e he.
  exists I=> i hi; exact: slice_flat_norm_swap (hI i hi).
have hWeak := current_flat_sequence_limit_weak hConv psi.
have hSample i : test k (E i) psi = slice_iterated_scalar_ball_mean a y (r i).
  have hEtaB := slice_iterated_ball_indicator_baire y (r i).
  have hProd := slice_iterated_bounded_baire_block_product hEtaB hB.
  pose a0 := fun w : X m => slice_iterated_ball_indicator y (r i) (p w) * b (q w).
  have hH := @federer_4_3_2_1 R h2 N m k U hU h hh TH hTH a0 psi hProd.
  pose J := test k (Ctr m k h hh TH hTH (slice_scalar_volume_form h2 a0)) psi.
  have hJ : is_measure_subset_integral xi (p @^-1` (B y (r i)))
      (real_total_integrand u) J%:E.
    apply: (@real_subset_integral_total R _ xi _ _ _ _ _ _).2 hH.
    - move=> w hw; rewrite /a0 /u /slice_iterated_ball_indicator.
      by case: pselect=> hW; [rewrite mul1r | case: hW].
    - move=> w hw; rewrite /a0 /slice_iterated_ball_indicator.
      by case: pselect=> hW; [case: hw | rewrite !mul0r].
  have hJ0 := @hFubini _ _ hJ.
  have hAJ := @slice_iterated_subset_scalar_integral_spec R [the choiceType of M n]
    mu hm (B y (r i)) a (@slice_iterated_ball_measurable R n y (r i)) ha.
  have hVal := EFin_inj (measure_integral_unique hAJ hJ0).
  change (test k (Ctr v k g hg ((euclidean_unit_ball_volume R n * (r i) ^+ n)^-1 *: S0 i)
    (hQ0 i) (tv v theta)) psi = slice_iterated_scalar_ball_mean a y (r i)).
  rewrite (@slice_iterated_contraction_scale R h2 N v k U hU g hg _ (S0 i)
    (hS0 i) _ _ hZ) current_value_scale.
  rewrite /S0 /eta.
  rewrite (@slice_iterated_ball_contraction R h2 N n v k U hU f g h hf hg hh
    hFirst hLast T hT y (r i) theta (hS0 i)).
  rewrite slice_iterated_ball_formE hBVal slice_iterated_block_scalar_volume.
  by rewrite /slice_iterated_scalar_ball_mean hVal /J /a0 /TH /hTH mulrC.
have hValue : test k (Ctr v k g hg (P y) (hP y) (tv v theta)) psi = a y.
  apply: (@norm_sequence_limit_unique R R^o (fun t : R^o => `|t|)
    (@scalar_absolute_value_norm R) (fun i => test k (E i) psi) _ _ hWeak).
  move=> e he; have [delta [hDelta hSmall]] := hMean e he.
  have [I hTail] := slice_iterated_reciprocal_tail hDelta.
  exists I=> i hi; rewrite hSample.
  have hPos : 0 < r i by rewrite /r invr_gt0 ltr0n.
  exact: hSmall (r i) hPos (hTail i hi).
change (is_measure_integral nu
  (real_total_integrand (fun z => b z * test k (H (join (y, z))) psi))
  (test k (Ctr v k g hg (P y) (hP y) (tv v theta)) psi)%:E).
rewrite hValue.
apply: (measure_integral_graph_equivalent _ hSec)=> z a0.
have hQJoin : q (join (y, z)) = z.
  change ((euclidean_block_split (join (y, z))).2 = z).
  by rewrite euclidean_block_joinK.
by rewrite !real_total_integrand_graph /u hQJoin.
Qed.

End SliceIteratedHorizontalTest.
