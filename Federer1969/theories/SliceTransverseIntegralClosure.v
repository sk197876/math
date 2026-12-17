(** Federer (1969), 4.3.11, p. 449: a slice at a prescribed level
    is integral when the nearby integral slices have bounded normal
    mass and converge in flat size. This is the closure statement of
    4.2.17(2), p. 414, after the enlargement of 4.1.29, p. 387. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  NormOpenDomainLaws HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm SmoothCompactSet LipschitzNeighbourhoodRetractUP
  CurrentSpaces CurrentBoundary CurrentMassSealed NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentMonotone IntegralCurrentGroupSpaces IntegralFlatCurrentMetric FlatCompactnessStatement FlatCompactnessTheorem
  CompactLipschitzRetractEnlargement MeasureUP MeasureBasic MeasureAlmostUP
  EuclideanLebesgueDimensions EuclideanClosedBallVolume EuclideanNoncenteredVitali MetricClosedBalls
  MetricOpenShrinking SliceIntegralGaugeMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegralClosure.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X=>fun _ : True=>@norm_full_domain_interior R X (NX N) x).
Local Notation Index := (smooth_compact_set (hNX N) U).
Local Notation I J := (@is_integral_current_supported_in R h2 N U hU k J).
Local Notation G J := (@integral_flat_current_metric R h2 N k U hU J).
Local Notation cv J := (@integral_flat_current_inclusion R h2 N k U hU J).
Local Notation Nm := (@current_normal_mass R h2 N U hU k).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable K : Index.
Variable s : XT n -> G K.
Variable V : set (XT n).
Hypotheses (hV : open V) (z : XT n) (hz : V z).
Variable c : R.
Hypothesis hAE : measure_almost_everywhere_on Leb V
  [set y | I K (cv K (s y)) /\ (Nm (cv K (s y))<=c%:E)%E].
Hypothesis hCont : forall P, nbhs (s z) P -> nbhs z (s @^-1` P).

(** Source for [slice_transverse_integral_closure]: the use of
    4.2.17(2), p. 414, for the integral membership in Federer
    4.3.11, p. 449. Every target ball has positive measure by
    2.7.16, p. 135. *)
Theorem slice_transverse_integral_closure :
  exists J : Index, smooth_compact_carrier K `<=` smooth_compact_carrier J /\
    I J (cv K (s z)) /\ (Nm (cv K (s z))<=c%:E)%E.
Proof.
have [J [hIn hRet]] := @compact_lipschitz_retract_enlargement R N U hU K.
have hKJ : smooth_compact_carrier K `<=` smooth_compact_carrier J.
  move=> x hx; exact: (norm_domain_interior_member (hNX N) (hIn x hx)).
pose embed := @slice_integral_flat_compact_inclusion R h2 N k U hU K J hKJ.
have hEmbed := @slice_integral_flat_compact_inclusion_continuous R h2 N k U hU K J hKJ.
pose Good := [set y | I K (cv K (s y)) /\ (Nm (cv K (s y))<=c%:E)%E].
have hGood : forall e : R, 0<e -> exists y : XT n,
    V y /\ Good y /\ mdist (embed (s z)) (embed (s y))<e.
  move=> e he.
  pose B := [set w : G J | mdist (embed (s z)) w<e].
  have hOb := @metric_open_ball_open R (G J) (embed (s z)) e.
  have hCent : B (embed (s z)).
    change (is_true (@mdist R (G J) (embed (s z)) (embed (s z))<e)).
    by rewrite mdistxx.
  have hB := open_nbhs_nbhs (conj hOb hCent).
  have hPullB : nbhs (s z) (embed @^-1` B) := hEmbed (s z) B hB.
  have hN := @filterI (XT n) (nbhs z) (nbhs_filter z) _ _
    (@hCont (embed @^-1` B) hPullB) (open_nbhs_nbhs (conj hV hz)).
  have [r hr hR] := (metricType_numDomainType.nbhs_mdistP z _).1 hN.
  pose A := @metric_closed_ball R [the metricType R of XT n] z (r/2).
  have hHalf : 0<r/2 by rewrite divr_gt0 // ltr0n.
  have hr' : r/2<r by rewrite ltr_pdivrMr ?ltr0n // mulr_natr ltrDl.
  apply: contrapT=> hNone.
  have hSub : A `<=` (V `\` Good).
    move=> y hy.
    have [hE hY] := hR y (le_lt_trans hy hr').
    split=> // hG; apply: hNone; by exists y.
  have hPos := euclidean_closed_ball_positive z hHalf.
  have hLe := @measure_mono R (XT n) Leb hLeb A _ hSub.
  by change (is_true (Leb A <= Leb (V `\` Good))%E) in hLe; rewrite hAE in hLe;
    move: (lt_le_trans hPos hLe); rewrite ltxx.
have hClosure : @flat_compactness_integral_set R h2 N k J c (embed (s z)).
  apply: (@flat_compactness_integral_closed R h2 N k J c _ hRet)=> e he.
  have [y [_ [[hI hM] hDist]]] := hGood e he.
  exists (embed (s y)); split=> //.
  change (I J (cv J (embed (s y))) /\ (Nm (cv J (embed (s y)))<=c%:E)%E).
  rewrite /embed slice_integral_flat_compact_inclusionE; split=> //.
  exact: (@integral_current_compact_monotone R h2 N U hU K J hKJ k _ hI).
exists J; split=> //.
change (I J (cv J (embed (s z))) /\ (Nm (cv J (embed (s z)))<=c%:E)%E) in hClosure.
by rewrite /embed slice_integral_flat_compact_inclusionE in hClosure.
Qed.
End IntegralClosure.
