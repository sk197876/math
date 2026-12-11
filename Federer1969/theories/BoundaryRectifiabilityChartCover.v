(** Federer (1969), 4.2.15, p. 412, lines 26–30: "Applying 3.2.18
    and 4.2.14 we cover ||T|| almost all of R^n by a sequence of
    ... sets psi_j(K_j)" with K_j compact in R^m, Lip(psi_j) <= 2,
    psi_j univalent on K_j and Lip[(psi_j | K_j)^-1] <= 2.  Each
    member F of the countable family of m rectifiable sets carrying
    ||T|| (BoundaryRectifiabilityCarrier) lies in a compact Lipschitz
    image W_F of finite Hausdorff measure (3.2.14, p. 251); 3.2.18,
    p. 255, with lambda = 2 covers H^m almost all of W_F, and the
    H^m null remainders are ||T|| null by 2.10.6 and 4.2.14,
    p. 410.  The charts are indexed by a countable set of pairs
    (F, i) instead of a single sequence, and they need not be
    disjoint; disjointness is not used below. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentDomain CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  IntegralCurrentInclusions CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws MeasurePushforward MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel LipschitzUP
  NormMetricScaleContinuity RectifiableSetUP HausdorffMeasure
  HausdorffClosedCoverAgreement MetricBoundedClosureLaws
  EuclideanRectifiableGlobalParametrization CompactLipschitzImageOrientation
  RectifiableCompactChartsUP RectifiableCompactCharts
  IntegralGeometricMeasure GeometricHausdorffNullComparison
  CurrentFlatNullVariation
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityDensityNull BoundaryRectifiabilityCarrier.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RectifiableEnvelope.
Variable R : realType.
Variables m n : nat.
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IS := (inner_metric_space (@euclidean_inner_productP R m.+1)).
Local Notation H := (@hausdorff_measure R IT m.+1).

(** Source for [rectifiable_compact_envelope]: an m rectifiable
    set lies in a compact Lipschitz image of finite H^m measure,
    Federer 3.2.14(1), p. 251, closing the bounded source as in the
    proof of 3.2.39, p. 275. *)
Lemma rectifiable_compact_envelope (F : set IT) :
  is_m_rectifiable m.+1 F ->
  exists W : set IT, compact W /\ F `<=` W /\
    is_measure_m_rectifiable H m.+1 W.
Proof.
move=> hF.
have [A [g [hA [hLip hImage]]]] :=
  @positive_rectifiable_global_parametrization R m n F hF.
have hK : compact (closure A) := euclidean_bounded_closure_compact hA.
have hg : continuous g.
  have [L [_ hBound]] := hLip.
  apply: (@metric_fixed_lipschitz_continuous R IS IT g L hBound.1) => x y.
  exact: hBound.2 x y Logic.I Logic.I.
exists (g @` closure A); split.
  by apply: continuous_compact => //; exact: continuous_subspaceT.
split.
  by rewrite -hImage => y [x hx <-]; exists x => //; exact: subset_closure.
exact: (@compact_lipschitz_image_measure_rectifiable R m.+1 n g (closure A)
  hLip hK).
Qed.

(** Source for [compact_hausdorff_measurable]: compact sets are
    H^m measurable, Federer 2.10.1, p. 169, and 2.2.3, p. 61. *)
Lemma compact_hausdorff_measurable (W : set IT) :
  compact W -> measure_measurable H W.
Proof.
move=> hW.
apply: (borel_regular_borel_measurable (hausdorff_measure_is_measure _ _)
  (hausdorff_measure_borel_regular _ _)).
exact: closed_borel_set (compact_closed (@metric_hausdorff R IT) hW).
Qed.
End RectifiableEnvelope.

Section ChartCover.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Variable k : nat.
Hypothesis hkn : (k.+1 <= n)%N.
Local Notation Src := (R_n R k.+1).
Local Notation H := (@hausdorff_measure R IT k.+1).
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : bd k T = 0.
Local Notation hT := hNormal.1.1.
Local Notation iv := (inner_variation hNormal).
Variable gamma : R.
Hypothesis hgamma : 0 <= gamma.
Hypothesis hIso : forall j, k = j.+1 ->
  @isoperimetric_inequality_with_constant R h2 n gamma j.
Hypothesis hRect : has_rectifiable_ball_boundaries hT.

(** Source for [hausdorff_null_variation_null]: H^m null sets are
    ||T|| null, by 2.10.6 (I^m_1 <= c H^m) and 4.2.14, p. 410. *)
Lemma hausdorff_null_variation_null (E : set IT) : H E = 0%E -> iv E = 0%E.
Proof.
move=> hE.
have hIG := @integral_geometric_hausdorff_null R n k.+1 hkn 1%E E (lexx _) hE.
have hFlat := normal_current_flat_finite_mass hNormal.
rewrite inner_variation_trace.
exact: (@current_flat_integral_geometric_null_variation_for_representation
  R h2 n k.+1 hkn Full hFull T hT E (ltn0Sn k) hFlat.1 hFlat.2
  (fun _ _ => Logic.I) hIG).
Qed.

(** Source for [chart_cover]: ||T|| almost all of R^n is covered by
    countably many compact charts psi_p(K_p) of 3.2.18, p. 255, with
    lambda = 2, Federer 4.2.15, p. 412, lines 26–30. *)
Theorem chart_cover :
  exists (D : set (set IT * nat)) (K : set IT * nat -> set Src)
    (psi : set IT * nat -> Src -> X),
    countable D /\
    (forall p, D p -> is_uniform_compact_rectifiable_chart 2 (K p) (psi p)) /\
    iv (~` \bigcup_(p in D) (psi p @` K p)) = 0%E.
Proof.
have hm := inner_variation_measure hNormal.
have [S [[Cf [hCf [hCfR hSeq]]] hSnull]] :=
  rectifiable_carrier hkn hCycle hgamma hIso hRect.
have hTwo : 1 < 2 :> R by rewrite ltr1n.
have hData (F : set IT) : exists KP : (nat -> set Src) * (nat -> Src -> X),
    Cf F -> exists W : set IT, F `<=` W /\
      (forall i, is_uniform_compact_rectifiable_chart 2 (KP.1 i) (KP.2 i)) /\
      H (W `\` \bigcup_i (KP.2 i @` KP.1 i)) = 0%E.
  case: (pselect (Cf F)) => [hF|hF]; last first.
    by exists (fun _ => set0, fun _ _ => 0).
  have [W [hW [hFW hWR]]] := rectifiable_compact_envelope (hCfR F hF).
  have [Kc [psic [hCharts [_ hNull]]]] := @federer_3_2_18 R k.+1 n 2 W hWR
    (@compact_hausdorff_measurable R k n W hW) hTwo.
  exists (Kc, psic) => _; exists W; split=> //; split=> //.
  by move=> i; exact: (hCharts i).1.
have [KP hKP] := choice hData.
pose K (p : set IT * nat) := (KP p.1).1 p.2.
pose psi (p : set IT * nat) := (KP p.1).2 p.2.
exists (Cf `*` setT), K, psi; split.
  exact: countableX hCf (countableP _).
split.
  move=> [F i] [hF _]; have [W [_ [hCh _]]] := hKP F hF.
  exact: hCh i.
have hRem F : Cf F -> exists W, F `<=` W /\
    iv (W `\` \bigcup_i (psi (F, i) @` K (F, i))) = 0%E.
  move=> hF; have [W [hFW [_ hNull]]] := hKP F hF.
  by exists W; split=> //; exact: hausdorff_null_variation_null.
have hRem2 F : exists W, Cf F -> F `<=` W /\
    iv (W `\` \bigcup_i (psi (F, i) @` K (F, i))) = 0%E.
  case: (pselect (Cf F)) => [hF|hF]; last by exists set0.
  by have [W hW] := hRem F hF; exists W.
have [Wf hWf] := choice hRem2.
have hU : iv (\bigcup_(F in Cf) (Wf F `\` \bigcup_i (psi (F, i) @` K (F, i))))
    = 0%E.
  apply: (@measure_null_countable_union R IT _ iv hm Cf) => // F hF.
  exact: (hWf F hF).2.
apply: (measure_null_subset hm _ (measure_null_union hm hSnull hU)).
move=> x hx; case: (pselect (S x)) => [hS|hS]; last by left.
right; rewrite hSeq in hS; have [F hF hFx] := hS.
exists F => //; split; first exact: (hWf F hF).1.
move=> [i _ hi]; apply: hx; exists (F, i) => //.
Qed.
End ChartCover.
