(** Federer (1969), 4.2.15, p. 413, lines 2–6: the disjoint balls
    B(a_i,r_i) of the approximation.  Given compact sets E_j whose union
    carries ||T||, and epsilon > 0, a finite disjoint family of closed
    balls B(x,r) with 0 < r <= 1 is chosen by the Vitali relation of
    2.8.18, p. 152, so that x lies in some E_j, B(x,r) lies in an open
    set V_j with ||T|| (V_j ~ E_j) small, T restricted to B(x,r) and its
    boundary are normal, its boundary is rectifiable, the family covers
    ||T|| almost all of R^n up to epsilon, and the sum of
    ||T|| [B(x,r) ~ E_j] is less than epsilon.  The open sets V_j
    replace the density points of 2.9.11 used in the printed proof. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finmap classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentIntegrationCriterion NormalisedCurrentSealed
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation MeasureUP MeasureBasic MeasureSplit
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureCountableClosure MeasureFiniteAdditivity MeasureCountableAdditivity
  MeasureFiniteUnionBound MeasureFinitePrefixError
  SetSequenceDisjointification RadonMeasureUP RadonApproximationBounds
  BorelRegularMeasureUP TopologicalBorel MetricClosedBalls MetricDiameterUP
  MetricDiameter CoveringRelationUP CenteredBallRelations
  CoveringRelationFineness EuclideanFiniteMeasureVitali NonnegativeSum
  LebesgueScalarMeasure EuclideanLebesgueBoxes
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityDensityNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ae_exists_below]: a property of L^1 almost all reals
    holds at some point of every interval (0,b), Federer 2.5.17,
    p. 111; used for the choice of r in 4.2.15, p. 411. *)
Lemma ae_exists_below (R : realType) (P : set R) (b : R) :
  measure_almost_everywhere (@lebesgue_scalar_measure R) P -> 0 < b ->
  exists r, 0 < r < b /\ P r.
Proof.
move=> hP hb; apply: contrapT => hNo.
have hsub : `]0, b[%classic `<=` ~` P.
  move=> x hx0 hx; move: hx0; rewrite /= in_itv /= => /andP [h0 h1].
  by apply: hNo; exists x; rewrite h0 h1.
have := measure_mono (lebesgue_scalar_is_measure R) hsub.
rewrite hP lebesgue_scalar_open_interval; last exact: ltW.
move=> h.
have : ((b - 0)%:E <= 0%:E)%E := h.
by rewrite lee_fin; lra.
Qed.

Section BallCover.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Variable k : nat.
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : bd k T = 0.
Local Notation hT := hNormal.1.1.
Local Notation iv := (inner_variation hNormal).
Hypothesis hRect : has_rectifiable_ball_boundaries hT.
Variable E : nat -> set X.
Hypothesis hE : forall j, @compact IT (E j).
Hypothesis hEnull : iv (~` \bigcup_j E j) = 0%E.
Variable c0 : R.
Hypothesis hc0 : iv (~` [set x | NX x <= c0]) = 0%E.

(** Source for [good_ball]: the radii r of Federer 4.2.15, p. 411,
    for which T restricted to B(x,r) and its boundary are normal
    (4.2.1, p. 395) and its boundary is rectifiable (hypothesis of
    4.2.15). *)
Definition good_ball (x : X) (r : R) : Prop :=
  @is_normal_current R h2 n Full hFull k.+1 (ball_restriction hT x r) /\
  @is_normal_current R h2 n Full hFull k (bd k (ball_restriction hT x r)) /\
  @is_rectifiable_current R h2 n Full hFull k
    (bd k (ball_restriction hT x r)).

(** Source for [good_ball_ae]: Federer 4.2.15, p. 411, hypothesis,
    and 4.2.1, p. 395: L^1 almost all positive radii are good. *)
Lemma good_ball_ae (x : X) :
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set r | 0 < r -> good_ball x r].
Proof.
have h := measure_almost_everywhere_and (lebesgue_scalar_is_measure R)
  (ball_restriction_normal_ae hNormal hCycle x) (hRect x).
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ h).
by move=> r [[h1 h1'] h3] hr; split; [|split; [|exact: h3]].
Qed.

(** Source for [ball_cover]: Federer 4.2.15, p. 413, lines 2–6,
    with the Vitali relation of 2.8.18, p. 152, and open sets
    V_j containing E_j with ||T|| (V_j ~ E_j) small (2.2.5, p. 62)
    in place of the density points of 2.9.11. *)
Theorem ball_cover (eps : R) : 0 < eps ->
  exists (B : {fset (set IT)}) (J : set IT -> nat) (ctr : set IT -> X)
    (rad : set IT -> R),
    (forall S, S \in B -> [/\ E (J S) (ctr S), 0 < rad S <= 1,
      NX (ctr S) <= c0, S = metric_closed_ball (ctr S : IT) (rad S) &
      good_ball (ctr S) (rad S)]) /\
    (forall S S', S \in B -> S' \in B -> S != S' -> S `&` S' = set0) /\
    (iv (~` \bigcup_(S in [set` B]) S) < eps%:E)%E /\
    (\sum_(S <- B) iv (S `\` E (J S)) < eps%:E)%E.
Proof.
move=> heps.
have hm := inner_variation_measure hNormal.
have hbr := inner_variation_borel_regular hNormal.
have hfin := inner_variation_finite hNormal.
have hBorelM (A : set IT) : closed A -> measure_measurable iv A.
  move=> hA; apply: (borel_regular_borel_measurable hm hbr).
  exact: closed_borel_set.
have hEm j : measure_measurable iv (E j).
  apply: hBorelM; apply: compact_closed; [exact: metric_hausdorff|exact: hE].
have hFin (A : set IT) : iv A = (fine (iv A))%:E.
  have h0 := measure_nonnegative hm A.
  rewrite fineK // ge0_fin_numE //; apply: le_lt_trans _ hfin.
  have hmA := @measure_mono R _ iv hm A setT (subsetT A). exact: hmA.
pose e4 := eps / 4.
have he4 : 0 < e4 by rewrite divr_gt0.
have [N hN] : exists N,
    (iv (setT `\` set_sequence_prefix E N) < e4%:E)%E.
  apply: (measure_finite_prefix_error hm (measure_measurable_whole hm)
    hfin hEm).
  by rewrite setTD hEnull lte_fin.
have hN0 : (0 : R) <= N%:R := ler0n _ _.
pose delta := e4 / (N%:R + 1).
have hdelta : 0 < delta by rewrite divr_gt0 //; lra.
have hRadon := @current_compact_open_ambient_variation_radon R h2 n k.+1
  Full hFull T hT hNormal.2.
have hmX := current_open_ambient_variation_measure hT.
have [V hV] : exists V : nat -> set X, forall j,
    @open XT (V j) /\ E j `<=` V j /\ (iv (V j `\` E j) < delta%:E)%E.
  have hEx j : exists W : set X,
      @open XT W /\ E j `<=` W /\ (iv (W `\` E j) < delta%:E)%E.
    have hEf : (iv (E j) < +oo)%E by rewrite hFin ltry.
    have [W [hW1 [hW2 [_ hW3]]]] :=
      radon_finite_open_error hmX hRadon (hEm j) hEf hdelta.
    by exists W.
  by have [V0 hV0] := choice hEx; exists V0.
pose Z := set_sequence_prefix E N `&` [set x : IT | NX x <= c0].
pose CP (p : nat * R * X) (S : set IT) :=
  [/\ (p.1.1 < N)%N, E p.1.1 p.2, 0 < p.1.2 <= 1, NX p.2 <= c0 &
    S = metric_closed_ball (p.2 : IT) p.1.2] /\
  S `<=` V p.1.1 /\ good_ball p.2 p.1.2.
pose Crel (x : IT) (S : set IT) := exists j r, CP (j, r, x) S.
have hCV x S : Crel x S -> centered_closed_ball_relation x S.
  by move=> [j [r [[_ _ /andP [hr _] _ ->] _]]]; exists r.
have hFine x : Z x -> covering_relation_fine_at Crel x.
  move=> [[j hj hEjx] hxc].
  have hVx : V j x by apply: (hV j).2.1.
  have hnb : nbhs (x : XT) (V j).
    by apply: open_nbhs_nbhs; split=> //; exact: (hV j).1.
  have [e0 he0 hball] :=
    (metricType_numDomainType.nbhs_mdistP (x : XT) (V j)).1 hnb.
  apply/(covering_relation_fine_iff_small_diameter Crel x).2 => e he.
  pose b := Num.min e0 (Num.min 1 (e / 4)).
  have hb : 0 < b by rewrite !lt_min he0 ltr01 divr_gt0.
  have [r [/andP [hr0 hrb] hgood]] := ae_exists_below (good_ball_ae x) hb.
  move: hrb; rewrite !lt_min => /and3P [hr1 hr2 hr3].
  exists (metric_closed_ball (x : IT) r); split.
    exists j, r; split.
      by split=> //; rewrite hr0 ltW.
    split; last exact: hgood hr0.
    move=> y hy; apply: hball; exact: le_lt_trans hy hr1.
  apply: (@le_lt_trans _ _ (r + r)%:E).
    apply: (metric_diameter_least (extended_metric_diameter_specification _)).
    - by rewrite lee_fin; lra.
    - move=> y z hy hz; rewrite lee_fin.
      exact: metric_closed_ball_diameter_bound hy hz.
  by rewrite lte_fin; lra.
have hVit := euclidean_finite_measure_centered_vitali hm hbr hfin.
have [G [hGC [hGcount [hGdisj hGnull]]]] :=
  @vitali_relation_selection R _ iv _ hVit Crel Z hCV hFine.
have [P hP] : exists P : set IT -> nat * R * X, forall S, G S -> CP (P S) S.
  have hEx S : exists p : nat * R * X, G S -> CP p S.
    case: (pselect (G S)) => [hS|hS]; last by exists (0%N, 0, 0).
    by have [x [_ [j [r hjr]]]] := hGC S hS; exists (j, r, x).
  by have [P0 hP0] := choice hEx; exists P0.
have hGm S : G S -> measure_measurable iv S.
  move=> hS; have [[_ _ _ _ ->] _] := hP S hS.
  apply: hBorelM; exact: metric_closed_ball_closed.
have hGd S S' : G S -> G S' -> S != S' -> forall x, S x -> S' x -> False.
  move=> hS hS' hne x hx hx'.
  have hne' : S <> S' by apply/eqP.
  have h0 := hGdisj S S' hS hS' hne'.
  by have : (S `&` S') x by []; rewrite h0.
have hUG : iv (\bigcup_(S in G) S) = nonnegative_sum G (fun S => iv S).
  exact: (@measure_countable_disjoint_additivity R IT
    [the choiceType of set IT] iv hm G (fun S => S) hGcount hGm hGd).
pose s0 := fine (iv (\bigcup_(S in G) S)).
have [B [hBG hBsum]] : exists B : {fset (set IT)},
    (forall S, S \in B -> G S) /\
    ((s0 - e4)%:E < \sum_(S <- B) iv S)%E.
  apply: contrapT => hNo.
  have hle : (nonnegative_sum G (fun S => iv S) <= (s0 - e4)%:E)%E.
    apply: nonnegative_sum_least => B hB.
    by rewrite leNgt; apply/negP => hlt; apply: hNo; exists B.
  rewrite -hUG (hFin (\bigcup_(S in G) S)) lee_fin -/s0 in hle.
  by move: hle; lra.
have hBd S S' : S \in B -> S' \in B -> S != S' ->
    forall x, S x -> S' x -> False.
  by move=> hS hS'; apply: hGd; apply: hBG.
have hUB : iv (\bigcup_(S in [set` B]) S) = \sum_(S <- B) iv S.
  exact: (@measure_finite_disjoint_additivity R IT
    [the choiceType of set IT] iv hm (fun S => S) B
    (fun S hS => hGm S (hBG S hS)) hBd).
have hUBm : measure_measurable iv (\bigcup_(S in [set` B]) S).
  apply: (measure_measurable_countable_union hm).
    exact: finite_set_countable (finite_fset B).
  by move=> S hS; apply: hGm; apply: hBG.
have hBsub : \bigcup_(S in [set` B]) S `<=` \bigcup_(S in G) S.
  by move=> y [S hS hy]; exists S => //; apply: hBG.
have hSplit := hUBm (\bigcup_(S in G) S).
rewrite setIidr // in hSplit.
have hRem : (iv (\bigcup_(S in G) S `\` \bigcup_(S in [set` B]) S) <
    e4%:E)%E.
  have hS1 : s0 = fine (iv (\bigcup_(S in [set` B]) S)) +
      fine (iv (\bigcup_(S in G) S `\` \bigcup_(S in [set` B]) S)).
    apply: EFin_inj; rewrite /s0 EFinD -!hFin; exact: hSplit.
  rewrite -hUB (hFin (\bigcup_(S in [set` B]) S)) lte_fin in hBsum.
  rewrite (hFin (_ `\` _)) lte_fin; lra.
have hCompl : (~` \bigcup_(S in [set` B]) S) `<=`
    ((((setT `\` set_sequence_prefix E N) `|`
      (~` [set x : IT | NX x <= c0])) `|`
     (Z `\` \bigcup_(S in G) S)) `|`
    ((\bigcup_(S in G) S) `\` \bigcup_(S in [set` B]) S)).
  move=> y hy.
  case: (pselect (set_sequence_prefix E N y)) => hp;
    last by left; left; left.
  case: (pselect (NX y <= c0)) => hc; last by left; left; right.
  case: (pselect ((\bigcup_(S in G) S) y)) => hg; last by left; right.
  by right.
have hU2 (A1 A2 : set IT) : (iv (A1 `|` A2) <= iv A1 + iv A2)%E.
  exact: (measure_binary_cover hm (fun x hx => hx)).
have hCov : (iv (~` \bigcup_(S in [set` B]) S) < eps%:E)%E.
  apply: le_lt_trans (measure_binary_cover hm hCompl) _.
  apply: (@le_lt_trans _ _ (iv (setT `\` set_sequence_prefix E N) +
    iv (\bigcup_(S in G) S `\` \bigcup_(S in [set` B]) S))%E).
    apply: leeD => //.
    apply: le_trans (hU2 _ _) _; rewrite hGnull adde0.
    by apply: le_trans (hU2 _ _) _; rewrite hc0 adde0.
  rewrite (hFin (setT `\` _)) (hFin (_ `\` \bigcup_(S in [set` B]) S)).
  rewrite -EFinD lte_fin.
  rewrite (hFin (setT `\` _)) lte_fin in hN.
  rewrite (hFin (_ `\` \bigcup_(S in [set` B]) S)) lte_fin in hRem.
  rewrite /e4 in hN hRem; lra.
pose J S := (P S).1.1.
pose rad S := (P S).1.2.
pose ctr S := (P S).2.
have hDm S : S \in B -> measure_measurable iv (S `\` E (J S)).
  move=> hS; apply: (measure_measurable_difference hm).
    by apply: hGm; apply: hBG.
  exact: hEm.
have hDd S S' : S \in B -> S' \in B -> S != S' ->
    forall x, (S `\` E (J S)) x -> (S' `\` E (J S')) x -> False.
  by move=> hS hS' hne x [hx _] [hx' _]; exact: hBd hS hS' hne x hx hx'.
have hSum : (\sum_(S <- B) iv (S `\` E (J S)) < eps%:E)%E.
  rewrite -(@measure_finite_disjoint_additivity R IT
    [the choiceType of set IT] iv hm (fun S => S `\` E (J S)) B hDm hDd).
  apply: (@le_lt_trans _ _
    (iv (\bigcup_(j : 'I_N) (V j `\` E j) : set IT))).
    apply: (measure_mono hm) => y [S hS [hy hyE]].
    have [[hJ _ _ _ _] [hSV _]] := hP S (hBG S hS).
    by exists (Ordinal hJ) => //=; split; [exact: hSV|exact: hyE].
  apply: le_lt_trans (@measure_finite_union_bound R IT 'I_N iv
    (fun j : 'I_N => V j `\` E j) hm) _.
  apply: (@le_lt_trans _ _ (\sum_(j : 'I_N) delta%:E)%E).
    by apply: lee_sum => j _; exact: ltW (hV j).2.2.
  rewrite sumEFin sumr_const card_ord lte_fin -mulr_natr.
  have hle : delta * N%:R <= e4.
    rewrite /delta mulrAC ler_pdivrMr; last lra.
    by apply: ler_wpM2l; [exact: ltW|lra].
  by apply: le_lt_trans hle _; rewrite /e4; lra.
exists B, J, ctr, rad; split.
  move=> S hS; have [[_ hE' hr hc hSb] [_ hg]] := hP S (hBG S hS).
  by split.
split.
  by move=> S S' hS hS' hne; apply: hGdisj; [apply: hBG|apply: hBG|
    move=> he; move: hne; rewrite he eqxx].
by split.
Qed.

End BallCover.
