(** Federer (1969), 4.2.15, p. 412, line 26, to p. 413, line 2:
    the sequence of compact chart images psi_j(K_j) covering ||T||
    almost all of R^n, together with the maps g_j of 2.10.43.  The
    countable family of BoundaryRectifiabilityChartCover is
    enumerated by a sequence E_j (empty for unused indices); for each
    j, psi_j and g_j are Lipschitzian, Lip(psi_j o g_j) <= 4 and
    psi_j(g_j(y)) = y for y in E_j. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentDomain CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  CurrentOpenAmbientVariationSealed MeasureUP MeasureBasic MeasureAlmostBasic
  LipschitzUP LipschitzBasic NormMetricScaleContinuity
  RectifiableCompactChartsUP BoundaryRectifiabilityIsoperimetric
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityDensityNull
  BoundaryRectifiabilityChartCover BoundaryRectifiabilityChartInverse.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ChartSequence.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Variable k : nat.
Hypothesis hkn : (k.+1 <= n)%N.
Local Notation Y := (R_n R k.+1).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k.+1)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R k.+1)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation IS := (inner_metric_space (@euclidean_inner_productP R k.+1)).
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

(** Source for [is_chart_sequence_member]: the data attached to
    psi_j(K_j) on p. 412, line 28, and p. 413, line 1, of Federer
    4.2.15. *)
Definition is_chart_sequence_member (E : set X) (psi : Y -> X)
    (g : X -> Y) : Prop :=
  @compact IT E /\ @is_metric_lipschitz R YT XT setT psi /\
  @is_metric_lipschitz R XT YT setT g /\
  @is_metric_lipschitz_bound R XT XT setT (fun x => psi (g x)) 4 /\
  forall y, E y -> psi (g y) = y.

(** Source for [chart_sequence]: Federer 4.2.15, p. 412,
    lines 26–30, and p. 413, line 1: a sequence of chart images
    covering ||T|| almost all of R^n, with the maps g_j of
    2.10.43, p. 201. *)
Theorem chart_sequence :
  exists (E : nat -> set X) (psi : nat -> Y -> X) (g : nat -> X -> Y),
    (forall j, is_chart_sequence_member (E j) (psi j) (g j)) /\
    iv (~` \bigcup_j E j) = 0%E.
Proof.
have [D [K [ps [hD [hCh hNull]]]]] :=
  chart_cover hkn hCycle hgamma hIso hRect.
have /countable_injP [f hf] := hD.
have [G hG] : exists G : set IT * nat -> X -> Y, forall p, D p ->
    @is_metric_lipschitz_bound R IT IS setT (G p) 2 /\
    (forall x, K p x -> G p (ps p x) = x).
  have hEx p : exists g : X -> Y, D p ->
      @is_metric_lipschitz_bound R IT IS setT g 2 /\
      (forall x, K p x -> g (ps p x) = x).
    case: (pselect (D p)) => [hp|hp]; last by exists (fun _ => 0).
    have [g hg] := chart_inverse_extension (hCh p hp).
    by exists g.
  by have [G0 hG0] := choice hEx; exists G0.
pose pick (j : nat) : option (set IT * nat) :=
  match pselect (exists p, D p /\ f p = j) with
  | left h => Some (projT1 (cid h))
  | right _ => None
  end.
have hPick j p : pick j = Some p -> D p.
  rewrite /pick; case: pselect => [h|h] // [<-].
  exact: (projT2 (cid h)).1.
have hPickD p : D p -> pick (f p) = Some p.
  move=> hp; rewrite /pick; case: pselect => [h|h]; last first.
    by exfalso; apply: h; exists p.
  have [hq hfq] := projT2 (cid h).
  by congr Some; apply: hf; rewrite ?inE.
pose E j := match pick j with Some p => ps p @` K p | None => set0 end.
pose psi j : Y -> X :=
  match pick j with Some p => ps p | None => fun _ => 0 end.
pose g j : X -> Y := match pick j with Some p => G p | None => fun _ => 0 end.
exists E, psi, g; split; last first.
  apply: (measure_null_subset (inner_variation_measure hNormal) _ hNull).
  move=> x hx [p hp hxp]; apply: hx; exists (f p) => //.
  by rewrite /E hPickD.
move=> j; rewrite /is_chart_sequence_member /E /psi /g.
case hj : (pick j) => [p|]; last first.
  have hZ (A B : metricType R) (z : B) : @is_metric_lipschitz R A B setT
      (fun _ => z).
    exists 1; split; first exact: ltr01.
    split; first exact: ler01.
    by move=> x y _ _; rewrite mdistxx mulr_ge0 // ?mdist_ge0.
  split; first exact: compact0.
  split; first exact: hZ.
  split; first exact: hZ.
  split; last by [].
  split; first by rewrite ler0n.
  by move=> x y _ _; rewrite mdistxx mulr_ge0 // ?mdist_ge0 ?ler0n.
have hp := hPick j p hj.
have [hGb hGK] := hG p hp.
have hPb := rectifiable_chart_global_bound (hCh p hp).
have hpc : continuous (ps p : IS -> IT).
  apply: (@metric_fixed_lipschitz_continuous R IS IT (ps p) 2 hPb.1).
  by move=> x y; exact: hPb.2 x y Logic.I Logic.I.
split.
  exact: (@continuous_compact IS IT (ps p) _ (continuous_subspaceT hpc)
    (rectifiable_chart_compact (hCh p hp))).
split; first by exists 2; split; [rewrite ltr0n|exact: hPb].
split; first by exists 2; split; [rewrite ltr0n|exact: hGb].
split.
  by have h4 := chart_retraction_bound (hCh p hp) hGb; exact: h4.
by move=> _ [x hx <-]; rewrite hGK.
Qed.
End ChartSequence.
