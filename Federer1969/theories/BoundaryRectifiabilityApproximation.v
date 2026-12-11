(** Federer (1969), 4.2.15, p. 413, lines 1–17: the rectifiable
    approximation of T.  For each of the disjoint balls B(x,r) of
    BoundaryRectifiabilityBallCover, centred in a chart image E_j, the
    current Q = (psi_j o g_j)_# [T restricted to B(x,r)] is
    rectifiable, has support in the fixed compact ball
    K0 = B(0, c0 + 5), and satisfies
    M[T restricted to B(x,r) - Q] <= (4^m + 1) ||T|| [B(x,r) ~ E_j].
    Summing over the balls gives M(T - sum Q) < epsilon, and the
    M closedness of R_(m,K0) (4.1.17, 4.1.24, p. 380) yields
    T in R_m(R^n). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finmap classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentSliceFlatLength
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentMeasurableRestrictionWhole CurrentSlicesUP CurrentSupportGeometry
  CurrentSupportAgreement CompactCurrentSetRestriction
  CurrentFlatCompactMeasurableRestriction IsotropyGroupTopology
  HomeomorphismUP InnerOwnNormTopology
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  MeasurePushforward CurrentRadonSupport FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  LipschitzUP LipschitzBasic RectifiableCurrentApproximationUP
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation
  RectifiableCurrentMassClosed RectifiableCurrentAlgebra
  RectifiableCurrentWitnesses MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureRestriction MeasureAlmostBasic MetricClosedBalls
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityRetraction BoundaryRectifiabilityLocalReplacement
  BoundaryRectifiabilityFiniteFamily BoundaryRectifiabilityDensityNull
  BoundaryRectifiabilityChartImage BoundaryRectifiabilityChartSequence
  BoundaryRectifiabilityReplacementSum BoundaryRectifiabilityBallCover.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ApproximationTools.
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
Local Notation UT := (current_domain R n Full).
Local Notation spt k := (@current_support R h2 n Full hFull k).

(** Source for [restriction_support_outside]: if A misses the open
    set O, then spt (S restricted to A) misses O, Federer 4.1.7,
    p. 356, as for 4.1.5, p. 355. *)
Lemma restriction_support_outside j (S : C j)
    (hS : @is_integration_representable_current R h2 n j Full hFull S)
    (A : set UT)
    (hA : measure_measurable
      (@NormalisedCurrent.measure R h2 n j Full hFull S hS) A)
    (O : set X) :
  @open XT O -> (forall z : UT, A z -> ~ O (set_val z)) ->
  spt j (@current_measurable_restriction R h2 n j Full hFull S hS A hA)
    `<=` ~` O.
Proof.
move=> hO hAO.
have hAgree := @current_support_difference_agreement R h2 n j Full hFull
  (@current_measurable_restriction R h2 n j Full hFull S hS A hA) 0 O hO.
have hSub : spt j (@current_measurable_restriction R h2 n j Full hFull
    S hS A hA - 0) `<=` (Full `&` ~` O).
  apply: hAgree => phi hphi; rewrite hom_value_zero hom_zeroE.
  apply: current_measurable_restriction_test_outside => z hz hAz.
  exact: hAO z hAz (hphi _ hz).
move=> x hx; have [_ hxO] : (Full `&` ~` O) x by apply: hSub; rewrite subr0.
exact: hxO.
Qed.

(** Source for [compact_inner_real]: the inner product metric and
    the norm metric of R^n give the same compact sets, Federer
    2.2.6 and 3.2.3, p. 243. *)
Lemma compact_inner_real (A : set X) : @compact IT A -> @compact XT A.
Proof.
move=> hA.
have hc := homeomorphism_continuous
  (inner_own_norm_homeomorphism (@euclidean_inner_productP R n)).
have h := @continuous_compact IT XT (fun x => x) A
  (continuous_subspaceT hc) hA.
by rewrite image_id in h.
Qed.

Lemma compact_real_inner (A : set X) : @compact XT A -> @compact IT A.
Proof.
move=> hA.
have hc := homeomorphism_inverse_continuous
  (inner_own_norm_homeomorphism (@euclidean_inner_productP R n)).
have h := @continuous_compact XT IT (fun x => x) A
  (continuous_subspaceT hc) hA.
by rewrite image_id in h.
Qed.

(** Source for [closed_ball_index_interior]: a point at distance at
    least 1 from the boundary of B(0,s) lies in its interior, as
    required by 4.1.28(2), p. 384. *)
Lemma closed_ball_index_interior (z : X) (s : R) :
  NX z + 1 <= s ->
  norm_domain_interior NX (smooth_compact_carrier (closed_ball_index 0 s)) z.
Proof.
move=> hz; exists 1; split=> // h hh.
change (NX (z + h - 0) <= s); rewrite subr0.
have ht := @real_seminorm_triangle R X NX hNX.1 z h.
by apply: le_trans ht _; lra.
Qed.

End ApproximationTools.

Section Approximation.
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
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation UT := (current_domain R n Full).
Variable k : nat.
Hypothesis hkn : (k.+1 <= n)%N.
Local Notation Y := (R_n R k.+1).
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : bd k T = 0.
Local Notation hT := hNormal.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n k.+1 Full hFull T hT).
Local Notation iv := (inner_variation hNormal).
Variable gamma : R.
Hypothesis hgamma : 0 <= gamma.
Hypothesis hIso : forall j, k = j.+1 ->
  @isoperimetric_inequality_with_constant R h2 n gamma j.
Hypothesis hRect : has_rectifiable_ball_boundaries hT.
Hypothesis hIsoTop : @isoperimetric_4_2_10_statement R h2 k.+1 k.
Variable c0 : R.
Local Notation K0 := (closed_ball_index 0 (c0 + 5)).
Local Notation Rect0 :=
  (@is_rectifiable_current_supported_in R h2 n k.+1 Full hFull K0).

Lemma iv_finite_value (A : set IT) : iv A = (fine (iv A))%:E.
Proof.
have hm := inner_variation_measure hNormal.
have h0 := measure_nonnegative hm A.
rewrite fineK // ge0_fin_numE //.
apply: le_lt_trans _ (inner_variation_finite hNormal).
exact: (@measure_mono R _ iv hm A setT (subsetT A)).
Qed.

(** Source for [ball_piece]: Federer 4.2.15, p. 413, lines 7–17:
    for a ball B(x,r) centred in E = psi(K) with r <= 1 and
    |x| <= c0, Q = (psi o g)_# [T restricted to B(x,r)] lies in
    R_(m,K0) and
    M[T restricted to B(x,r) - Q] <= (4^m + 1) ||T|| [B(x,r) ~ E]. *)
Lemma ball_piece (E : set X) (psi : Y -> X) (g : X -> Y) (x : X) (r : R) :
  is_chart_sequence_member E psi g -> E x -> 0 < r <= 1 -> NX x <= c0 ->
  good_ball hNormal x r ->
  exists Q : C k.+1, Rect0 Q /\
    (M k.+1 (ball_restriction hT x r - Q) <=
      ((4 ^+ k.+1 + 1) *
        fine (iv (metric_closed_ball (x : IT) r `\` E)))%:E)%E.
Proof.
move=> [hEc [hPsi [hG [hL hFix]]]] hEx /andP [hr0 hr1] hxc [hVN [hBN hBR]].
pose V := ball_restriction hT x r.
have hVflat := (normal_current_flat_finite_mass hVN).1.
pose f := chart_map psi g.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 n n k.+1 Full Full
  hFull hFull f (fun _ _ => Logic.I) (chart_map_local hPsi hG) V hVflat.
exists Q; split.
  have hQR : @is_rectifiable_current R h2 n Full hFull k.+1 Q :=
    chart_pushforward_rectifiable hPsi hG hVflat hVN hBR hIsoTop.
  have hQspt y : spt k.+1 Q y -> NX y + 1 <= c0 + 5.
    move=> hy.
    have [z hz <-] := @current_flat_lipschitz_pushforward_support R h2 n n
      k.+1 Full Full hFull hFull f (fun _ _ => Logic.I)
      (chart_map_local hPsi hG) V hVflat y hy.
    have hzx : NX (z - x) <= r := ball_restriction_support_ball hz.
    have hfx : f x = x := hFix x hEx.
    have hLz := hL.2 z x Logic.I Logic.I.
    change (is_true (NX (f z - f x) <= 4 * NX (z - x))) in hLz.
    rewrite hfx in hLz.
    have ht := @real_seminorm_triangle R X NX hNX.1 (f z - x) x.
    rewrite subrK in ht.
    have h4 : 4 * NX (z - x) <= 4 * r by rewrite ler_pM2l.
    lra.
  have hsub : spt k.+1 Q `<=` smooth_compact_carrier K0.
    move=> y hy; change (NX (y - 0) <= c0 + 5); rewrite subr0.
    have := hQspt y hy; lra.
  have hcpt := current_support_compact_bound hsub.
  exact: ((federer_4_1_28 hcpt (ltn0Sn k)).1.1 hQR K0
    (fun y hy => closed_ball_index_interior (hQspt y hy))).
have hVrep := hVN.1.1.
pose muV := @NormalisedCurrent.measure R h2 n k.+1 Full hFull V hVrep.
have hEXT : @compact XT E := compact_inner_real hEc.
pose PE := [set z : UT | E (set_val z)].
pose PN := [set z : UT | ~ E (set_val z)].
have hPEm : measure_measurable muV PE :=
  compact_current_set_variation_measurable hEXT hVrep.
have hPNm : measure_measurable muV PN := measure_measurable_complement hPEm.
have hPEc : compact PE := set_type_compact_preimage hEXT (fun _ _ => Logic.I).
pose W := @current_measurable_restriction R h2 n k.+1 Full hFull V hVrep
  PE hPEm.
pose W' := @current_measurable_restriction R h2 n k.+1 Full hFull V hVrep
  PN hPNm.
have hWflat : @is_flat_current R h2 n k.+1 Full hFull W :=
  current_flat_compact_measurable_restriction hPEc hPEm hVflat.
have hVW : V = W + W'.
  apply: current_measurable_restriction_complement_pair => z.
  by split=> [h hn|h]; [exact: hn h|apply: contrapT].
have hVmW : V - W = W' by rewrite {1}hVW [W + W']addrC addrK.
have hEq : M k.+1 (V - W) = iv (metric_closed_ball (x : IT) r `\` E).
  rewrite hVmW current_measurable_restriction_mass.
  rewrite (current_measurable_restriction_variation hVrep).
  rewrite /measure_restrict /inner_variation.
  rewrite (current_open_ambient_variation_actual hT) /measure_pushforward.
  congr (mu _); rewrite -inner_ball_preimage.
  by apply/seteqP; split=> z hz; exact: hz.
have hfinVW : (M k.+1 (V - W) < +oo)%E by rewrite hEq iv_finite_value ltry.
have hEclosed : @closed XT E := compact_closed (@metric_hausdorff R XT) hEXT.
have hWspt : spt k.+1 W `<=` E.
  have h := @restriction_support_outside R h2 n k.+1 V hVrep PE hPEm (~` E)
    (closed_openC hEclosed) (fun z hz hn => hn hz).
  by move=> y hy; have := h y hy; rewrite /= => /contrapT.
have hb := chart_pushforward_mass_bound hPsi hG hL hFix hVflat hWflat
  hWspt hfinVW.
rewrite -opprB current_mass_negate.
by rewrite hEq in hb.
Qed.

(** Source for [approximation_supported]: Federer 4.2.15, p. 413,
    lines 2–17: if spt T lies in B(0,c0), then for every epsilon > 0
    the sum Q of the currents (psi_j o g_j)_# [T restricted to
    B(x,r)] over the balls of [ball_cover] lies in R_(m,K0) and
    M(T - Q) < epsilon; hence T lies in R_(m,K0) by 4.1.17,
    p. 374, and 4.1.24, p. 380. *)
Theorem approximation_supported :
  (forall x, spt k.+1 T x -> NX x <= c0) -> Rect0 T.
Proof.
move=> hc0.
have hm := inner_variation_measure hNormal.
have hFinT := (normal_current_flat_finite_mass hNormal).2.
have hc0iv : iv (~` [set x : X | NX x <= c0]) = 0%E.
  have hnull : iv [set x : IT | ~ spt k.+1 T x] = 0%E.
    rewrite /inner_variation (current_open_ambient_variation_actual hT).
    by rewrite /measure_pushforward; exact: current_radon_outside_support_null.
  apply: (measure_null_subset hm _ hnull) => x hx hspt.
  exact: hx (hc0 x hspt).
apply: rectifiable_current_mass_closed => eps heps.
have [E [psi [g [hmem hEnull]]]] :=
  chart_sequence hkn hCycle hgamma hIso hRect.
pose c1 : R := 4 ^+ k.+1 + 1.
have h4 : (0 : R) <= 4 ^+ k.+1 by apply: exprn_ge0.
have hc1 : 0 < c1 by rewrite /c1; lra.
pose eps' := eps / (c1 + 1).
have heps' : 0 < eps' by rewrite divr_gt0 //; lra.
have hEc j : @compact IT (E j) by have [h _] := hmem j.
have [B [J [ctr [rad [hB [hBd [hCov hSum]]]]]]] :=
  ball_cover hCycle hRect hEc hEnull hc0iv heps'.
pose pre (S : set IT) : set UT := set_val @^-1` S.
have hpreB (S : set IT) : S \in B -> pre S =
    @current_slice_closed_sublevel R n Full (ball_distance (ctr S)) (rad S).
  move=> hS; have [_ _ _ hSb _] := hB S hS.
  by rewrite /pre {1}hSb inner_ball_preimage.
have [Qe hQeP] : exists Qe : set UT -> C k.+1 * R, forall S, S \in B ->
    Rect0 (Qe (pre S)).1 /\
    (M k.+1 (ball_restriction hT (ctr S) (rad S) - (Qe (pre S)).1) <=
      ((Qe (pre S)).2)%:E)%E /\
    (Qe (pre S)).2 = c1 * fine (iv (S `\` E (J S))).
  have hEx (A : set UT) : exists p : C k.+1 * R, forall S, S \in B ->
      pre S = A -> Rect0 p.1 /\
      (M k.+1 (ball_restriction hT (ctr S) (rad S) - p.1) <= p.2%:E)%E /\
      p.2 = c1 * fine (iv (S `\` E (J S))).
    case: (pselect (exists S, S \in B /\ pre S = A)) =>
      [[S [hS hSA]]|hno]; last first.
      by exists (0, 0) => S hS hSA; exfalso; apply: hno; exists S.
    have [hE' hr hc hSb hgood] := hB S hS.
    have [Q [hQR hQM]] := ball_piece (hmem (J S)) hE' hr hc hgood.
    exists (Q, c1 * fine (iv (S `\` E (J S)))) => S' hS' hS'A.
    have hSS' : S' = S.
      by apply: full_preimage_inj; rewrite -/(pre S') -/(pre S) hS'A hSA.
    rewrite hSS'; split=> //; split=> //.
    by have := hQM; rewrite -hSb.
  have [Qe hQe] := choice hEx.
  by exists Qe => S hS; exact: hQe (pre S) S hS erefl.
pose s := map pre (enum_fset B).
have hsMeasurable A : A \in s -> measure_measurable mu A.
  move=> /mapP [S hSB ->]; rewrite (hpreB S hSB).
  exact: (@current_slice_closed_sublevel_measurable R h2 n Full hFull
    (ball_distance (ctr S)) (ball_distance_continuous (a:=ctr S)) k.+1 T hT
    (rad S)).
have hsUniq : uniq s.
  rewrite map_inj_in_uniq ?fset_uniq // => S S' _ _.
  exact: full_preimage_inj.
have hsDisjoint A A' : A \in s -> A' \in s -> A != A' -> A `&` A' = set0.
  move=> /mapP [S hSB ->] /mapP [S' hSB' ->] hNe.
  have hSS' : S != S' by apply: contraNneq hNe => ->.
  have h0 := hBd S S' hSB hSB' hSS'.
  apply/seteqP; split=> [y [hy hy']|y //].
  have : (S `&` S') (set_val y) by split.
  by rewrite h0.
pose Q (A : set UT) := (Qe A).1.
pose e (A : set UT) := (Qe A).2.
have hQ A (hA : measure_measurable mu A) : A \in s ->
    (M k.+1 (@current_measurable_restriction R h2 n k.+1 Full hFull T hT
      A hA - Q A) <= (e A)%:E)%E.
  move=> /mapP [S hSB hAS]; subst A.
  have [_ [hM _]] := hQeP S hSB.
  rewrite (@current_measurable_restriction_set_congruence R h2 n k.+1 Full
    hFull T hT _ _ hA (@current_slice_closed_sublevel_measurable R h2 n Full
    hFull (ball_distance (ctr S)) (ball_distance_continuous (a:=ctr S)) k.+1
    T hT (rad S)) (hpreB S hSB)).
  exact: hM.
have hFam := restriction_family_replacement_mass hsMeasurable hsUniq
  hsDisjoint hQ hFinT.
exists (\sum_(A <- s) Q A); split.
  rewrite big_seq; apply: big_ind => [|U1 U2 hU1 hU2|A].
  - exact: (@rectifiable_current_zero R h2 n k.+1 Full hFull K0).
  - exact: rectifiable_current_add.
  - by move=> /mapP [S hSB ->]; exact: (hQeP S hSB).1.
apply: le_lt_trans hFam _.
have hRem : ball_family_remainder s = pre (~` \bigcup_(S in [set` B]) S).
  apply/seteqP; split=> z hz.
  - move=> [S hS hSz]; apply: hz; exists (index (pre S) s) => //.
    rewrite nth_index //; apply/mapP; exists S => //.
  - move=> [j _ hj]; case: (ltnP j (size s)) => hjs.
      have /mapP [S hSB hSj] := mem_nth set0 hjs.
      by apply: hz; exists S => //; rewrite hSj in hj.
    by rewrite nth_default in hj.
have hmuRem : mu (ball_family_remainder s) =
    iv (~` \bigcup_(S in [set` B]) S).
  rewrite hRem /inner_variation (current_open_ambient_variation_actual hT).
  by rewrite /measure_pushforward.
have hSumE : \sum_(A <- s) e A =
    c1 * \sum_(S <- B) fine (iv (S `\` E (J S))).
  rewrite big_map mulr_sumr; apply: eq_big_seq => S hS.
  exact: (hQeP S hS).2.2.
rewrite (eq_big_seq (fun S => (fine (iv (S `\` E (J S))))%:E)) in hSum;
  last by move=> S _; exact: iv_finite_value.
rewrite sumEFin lte_fin in hSum.
rewrite iv_finite_value lte_fin in hCov.
rewrite hmuRem hSumE lte_fin.
have hP : c1 * \sum_(S <- B) fine (iv (S `\` E (J S))) < eps' * c1.
  by rewrite mulrC ltr_pM2r.
have hc11 : c1 + 1 != 0 by rewrite gt_eqF //; lra.
have hE : eps' * c1 + eps' = eps.
  by rewrite /eps' -[X in _ + X]mulr1 -mulrDr divfK.
lra.
Qed.

End Approximation.
