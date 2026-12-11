(** Federer (1969), 4.5.9, p. 488. Bounds by positive compact gauges
    pulled back from the base pass to a weak limit and bound its
    projected variation on every set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentIntegrationCriterion CurrentWeakSequenceLimit NormalisedCurrentSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  DistributionVariationDomain DistributionVariationUP DistributionVariationBasic
  DistributionFiniteGaugeBound DistributionFiniteVariationUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  IsotropyGroupTopology MeasureUP MeasureBasic MeasurePushforward RadonMeasureUP
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice
  CompactSupportUniformBound CompactCutoffUP CompactCutoff
  LocalizedCompactCutoffUP LocalizedCompactCutoff CompactCutoffPlateau
  CompactOpenContentUP RadonBorelRegularity RadonPositiveCompactOpenContent
  ExtendedRealBoundsUP RealTotalCharacteristicBounds
  RadonCompactScalarIntegral MeasureIntegralUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphWeakProjectedVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation A := (A_m X R^o m).
Local Notation AN := (@current_form_comass R h2 n m).
Local Notation hAN := (@current_form_comass_real_norm R h2 n m).
Local Notation D := (@current_test_space R h2 n U hU m).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation act := (@current_value R h2 n U hU m).
Local Notation tv := (@current_test_value R h2 n U hU m).
Local Notation hE := (@current_smooth_space_laws R h2 n U hU m).
Local Notation dv := (@distribution_domain_values R XT U A D
  (smooth_test_values_hom hE)).
Local Notation rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation amb Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n m U hU Q hQ).
Local Notation Kplus Z :=
  (positive_function_lattice (@compactly_supported_continuous_functions R Z)).

Variable Y : topologicalType.
Variable p : XT -> Y.
Hypothesis hp : continuous p.
Local Notation pU := (fun x : UT => p (set_val x)).
Variable nu : set Y -> \bar R.
Hypotheses (hn : is_measure nu) (hr : is_radon_measure nu).
Local Notation F := (@radon_positive_compact_integral R Y nu hn hr).

(** Source for [subgraph_projected_domain_continuous]: the projection
    on the actual current domain used in Federer 4.5.9, p. 488, is
    continuous. This uses the original inclusion of the open domain,
    supporting 2.2.5, p. 63, on inverse images. *)
Local Lemma subgraph_projected_domain_continuous : continuous pU.
Proof.
apply/(@continuousP UT Y pU) => V hV.
change (open ((@set_val XT U) @^-1` (p @^-1` V))).
apply: ((@continuousP UT XT (@set_val XT U)).1
  (@set_type_val_continuous XT U)).
exact: ((@continuousP XT Y p).1 hp V hV).
Qed.

(** Source for [subgraph_projected_compact_majorant]: in the weak-limit
    passage in Federer 4.5.9, p. 488, gauges pulled back from the base
    dominate every positive compact target gauge. The projection of its
    support is compact, so use the cutoff of 2.5.13, p. 106. *)
Local Lemma subgraph_projected_compact_majorant (g : UT -> R) :
  Kplus UT g -> exists h : Y -> R, Kplus Y h /\ forall x, g x <= h (pU x).
Proof.
move=> hg.
have [M [hM hB]] := compact_support_uniform_bound hg.1.
pose P := pU @` (real_function_support g).
have hP : compact P.
  exact: continuous_compact
    (continuous_subspaceT subgraph_projected_domain_continuous) hg.1.2.
pose chi := @compact_cutoff R Y P (radon_hausdorff hr)
  (radon_locally_compact hr) hP.
have hChi := @compact_cutoff_specification R Y P (radon_hausdorff hr)
  (radon_locally_compact hr) hP.
pose h y := M * chi y.
have hPos y : 0 <= h y := mulr_ge0 hM (andP (compact_cutoff_range hChi y)).1.
exists h; split.
  split; last exact: hPos.
  exact: (function_lattice_scale
    (@compactly_supported_continuous_functions_lattice R Y)
    hM (compact_cutoff_function hChi)).
move=> x; case: (pselect (real_function_support g x)) => hx.
  have hPx : P (pU x) by exists x.
  have hOne : chi (pU x) = 1 := compact_cutoff_on_set hChi hPx.
  rewrite /h hOne mulr1.
  exact: le_trans (ler_norm _) (hB x).
by rewrite (real_function_zero_off_support hx); exact: hPos.
Qed.

Variables (u : nat -> C) (Q : C).
Hypothesis hWeak : @is_current_weak_sequence_limit R h2 n m U hU u Q.
Hypothesis hBounds : forall h : Y -> R, Kplus Y h ->
  exists b : nat -> R,
    (forall eps : R, 0 < eps -> exists N : nat, forall i : nat, (N <= i)%N ->
      `|b i - F h| < eps) /\
    (forall i (phi : D), (forall x : UT, AN (tv phi (set_val x)) <= h (pU x)) ->
      act (u i) phi <= b i).

(** Source for [subgraph_weak_projected_test_bound]: the weak limit in
    Federer 4.5.9, p. 488, inherits the original bounds on each test
    dominated by a pulled-back gauge. Both real convergences are used
    at the same sequence index. *)
Lemma subgraph_weak_projected_test_bound (h : Y -> R) :
  Kplus Y h -> forall phi : D,
  (forall x : UT, AN (tv phi (set_val x)) <= h (pU x)) -> act Q phi <= F h.
Proof.
move=> hh phi hPhi.
have [b [hLimit hBound]] := @hBounds h hh.
apply/ler_addgt0Pr => eps heps.
have hHalf : 0 < eps / 2 by lra.
have [N hN] := hLimit _ hHalf.
have [M hM] := @hWeak phi (eps / 2) hHalf.
have hNC := hN (maxn N M) (leq_maxl N M).
have hMC := hM (maxn N M) (leq_maxr N M).
have hBC := hBound (maxn N M) phi hPhi.
move: hMC hNC; rewrite !ltr_norml => /andP [hMlo hMhi] /andP [hNlo hNhi].
by lra.
Qed.

(** Source for [subgraph_weak_projected_representable]: the projected
    bounds on p. 488 of Federer 4.5.9 imply integration representability
    by the finite original gauge criterion of 4.1.5, pp. 349–350. *)
Lemma subgraph_weak_projected_representable : rep Q.
Proof.
apply: (@current_integration_finite_gauge_criterion R h2 n m U hU Q).1
  => g hg.
have [h [hh hgh]] := subgraph_projected_compact_majorant hg.
have hGauge phi : (forall x, AN (dv phi x) <= g x) -> act Q phi <= F h.
  move=> hPhi; apply: (subgraph_weak_projected_test_bound hh) => x.
  exact: le_trans (hPhi x) (hgh x).
have [b [hb _]] := @distribution_finite_gauge_from_test_bound R UT A AN hAN
  D dv (act Q) g (F h) hg.2 hGauge.
by exists b.
Qed.

Variable hQ : rep Q.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU Q hQ).
Local Notation hRep := (@NormalisedCurrent.laws R h2 n m U hU Q hQ).
Local Notation hBase := (normalised_distribution_representation_laws hRep).
Local Notation hm := (distribution_representation_measure hBase).
Local Notation hmR := (distribution_representation_radon hBase).
Local Notation G := (@radon_positive_compact_integral R UT mu hm hmR).

(** Source for [subgraph_weak_projected_gauge_bound]: the positive
    compact gauges in the weak-limit passage of Federer 4.5.9, p. 488,
    use the actual variation of 4.1.5, p. 349. A compact target gauge
    below a base pullback has integral at most the base bound. *)
Local Lemma subgraph_weak_projected_gauge_bound (g : UT -> R) (h : Y -> R) :
  Kplus UT g -> Kplus Y h -> (forall x, g x <= h (pU x)) -> G g <= F h.
Proof.
move=> hg hh hgh.
have [b [hGauge hI]] := normalised_distribution_original_gauge hRep hg.
have hEq := measure_integral_unique hI
  (@radon_positive_compact_integral_laws R UT mu hm hmR g hg).
have hBound phi : (forall x, AN (dv phi x) <= g x) -> act Q phi <= F h.
  move=> hPhi; apply: (subgraph_weak_projected_test_bound hh) => x.
  exact: le_trans (hPhi x) (hgh x).
have hLe := @distribution_variation_least_finite_bound R UT A AN D dv
  (act Q) g b%:E (F h) hGauge hBound.
by rewrite hEq lee_fin in hLe.
Qed.

(** Source for [subgraph_weak_projected_variation_open]: the original
    projected variation is bounded on open base sets in Federer 4.5.9,
    p. 488. Apply compact inner regularity of 2.2.5, p. 63, to the
    inverse image and choose nested cutoffs as in 2.5.14, p. 108. *)
Lemma subgraph_weak_projected_variation_open (V : set Y) :
  open V -> (mu (pU @^-1` V) <= nu V)%E.
Proof.
move=> hV.
have hP := subgraph_projected_domain_continuous.
have hPre : open (pU @^-1` V) := (@continuousP UT Y pU).1 hP _ hV.
apply: (@radon_inner_least R UT mu hmR _ hPre (nu V)) => K hK hKV.
pose P := pU @` K.
have hPK : compact P := continuous_compact (continuous_subspaceT hP) hK.
have hPV : P `<=` V by move=> _ [x hx <-]; exact: hKV x hx.
have [h [O [hCut [hO [hPO hPlateau]]]]] :=
  @localized_compact_cutoff_plateau R Y P V (radon_hausdorff hr)
    (radon_locally_compact hr) hPK hV hPV.
pose W := pU @^-1` O.
have hW : open W := (@continuousP UT Y pU).1 hP _ hO.
have hKW : K `<=` W by move=> x hx; apply: hPO; exists x.
pose g := @localized_compact_cutoff R UT K W (radon_hausdorff hmR)
  (radon_locally_compact hmR) hK hW hKW.
have hCutG := @localized_compact_cutoff_specification R UT K W
  (radon_hausdorff hmR) (radon_locally_compact hmR) hK hW hKW.
have hg := localized_compact_cutoff_laws hCutG.
have hh := localized_compact_cutoff_laws hCut.
have hPosG : Kplus UT g.
  split; first exact: compact_cutoff_function hg.
  by move=> x; exact: (andP (compact_cutoff_range hg x)).1.
have hPosH : Kplus Y h.
  split; first exact: compact_cutoff_function hh.
  by move=> y; exact: (andP (compact_cutoff_range hh y)).1.
have hgh x : g x <= h (pU x).
  case: (pselect (W x)) => hx.
    by rewrite (hPlateau _ hx); exact: (andP (compact_cutoff_range hg x)).2.
  have hOut : ~ real_function_support g x.
    move=> hIn; apply: hx.
    exact: (@localized_compact_cutoff_support R UT K W g hCutG x hIn).
  rewrite (real_function_zero_off_support hOut).
  exact: (hPosH.2 (pU x)).
have hG := @radon_positive_compact_integral_laws R UT mu hm hmR.
have hF := @radon_positive_compact_integral_laws R Y nu hn hr.
have hLower : (1%:E * mu K <= (G g)%:E)%E.
  apply: (@real_total_integral_level_lower_bound R UT mu hm K g _ 1
    (@radon_compact_measurable R UT mu hm hmR K hK) ltr01 (hG g hPosG)).
    exact: hPosG.2.
  move=> x hx; have hOne : g x = 1 := compact_cutoff_on_set hg hx.
  by rewrite hOne.
rewrite mul1e in hLower.
have hOrder : ((G g)%:E <= (F h)%:E)%E.
  rewrite lee_fin.
  exact: subgraph_weak_projected_gauge_bound hPosG hPosH hgh.
have hUpp := @radon_positive_compact_open_content R Y nu hn hr F
  (radon_locally_compact hr) hF V hV.
apply: (le_trans hLower); apply: (le_trans hOrder).
apply: (extended_real_supremum_upper hUpp).
exists h; split => //; split; first exact: compact_cutoff_function hh.
split; first exact: compact_cutoff_range hh.
exact: (@localized_compact_cutoff_support R Y P V h hCut).
Qed.

(** Source for [subgraph_weak_projected_variation]: the weak-limit
    variation bound used in Federer 4.5.9 (11), p. 488, for every base
    subset by Radon outer regularity, 2.2.5, p. 63. The ambient measure
    is the original variation of 4.1.28, p. 385. Supporting lemma. *)
Theorem subgraph_weak_projected_variation (B : set Y) :
  (measure_pushforward p (amb Q hQ) B <= nu B)%E.
Proof.
rewrite current_open_ambient_variation_actual.
change (mu (pU @^-1` B) <= nu B)%E.
apply: (@radon_outer_greatest R Y nu hr B (mu (pU @^-1` B)))
  => V hV hBV.
apply: le_trans (subgraph_weak_projected_variation_open hV).
apply: (measure_mono hm) => x hx; exact: hBV (pU x) hx.
Qed.

End SubgraphWeakProjectedVariation.
