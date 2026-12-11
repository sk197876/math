(** Federer (1969), 4.2.15, pp. 411--412, modulo nu on p. 431:
    the small-lower-density locus has zero modular variation. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets cardinality finmap reals constructive_ereal topology lra ring
  num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  IsotropyGroupTopology CurrentDomain CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentSlicesUP SmoothCompactSet MetricClosedBalls
  MetricDiameterUP MetricDiameter IntegralCurrentClassesUP MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureSupport MeasureSupportLaws RadonSupport RadonMeasureUP
  RadonBorelRegularity BorelRegularMeasureUP NonnegativeSum
  LebesgueScalarMeasure
  MeasurePushforward CoveringRelationUP CenteredBallRelations
  CoveringRelationFineness EuclideanFiniteMeasureVitali EuclideanBallVolume
  MeasureIndexedCover VitaliMassObstruction RealPower MeasureCountableClosure
  MetricDensities FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuInterior FlatChainsModNuSplit
  FlatChainsModNuSplitDifference FlatChainsModNuSize
  NuDeformationStatement NuDeformationClasses
  NuDeformationTranslationVariation NuDeformationWeightedConvergenceCurrent
  DeformationTheoremStatement IntegralClosureBall
  BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement BoundaryRectifiabilityApproximation
  BoundaryRectifiabilityDensityNull NuBoundaryDensityBallMass
  NuBoundaryDensityLocalReplacement NuBoundaryDensityFiniteReplacement
  NuBoundaryDensityThreshold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityNull.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ET := (inner_metric_space ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation gifIn J p :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p J).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation VV p := (@nu_variation R h2 n Full hFull nu p).
Local Notation Fnu J p := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation splitW p := (@nu_split_witness R h2 n Full hFull nu p).
Local Notation part p := (@nu_split_part R h2 n Full hFull nu p).
Local Notation rectMod p := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation gamma p := (@deformation_theorem_constant R n p).
Local Notation B a r := (@closed_ball_index R n a r).
Local Notation int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation pre A := ([set z : UT | A (set_val z)]).
Variable j : nat.
Variable T : C j.+1.
Hypotheses (hT : gif j.+1 T) (hMT : (Mnu j.+1 T < +oo)%E).
Hypothesis hCycle : Cong j (bd j T) 0.
Hypothesis hNu : (0 < nu)%N.
Local Notation Ball x r := (@current_slice_closed_sublevel R n Full
  (ball_distance x) r).
Hypothesis hRect : forall x : X, measure_almost_everywhere L1
  [set r | 0 < r -> rectMod j (bd j (part j.+1 (Ball x r) T))].
Local Notation mu := (@nu_deformation_variation R h2 n nu j.+1 T).
Local Notation mt := (fine (Mnu j.+1 T)).
Local Notation f x := (@nu_boundary_density_ball_mass R h2 n nu j T x).
Local Notation c := (replacement_constant (gamma j) j.+1).
Local Notation eta := (c ^+ j.+1 / (2 * euclidean_unit_ball_volume R j.+1)).
Local Notation low :=
  [set x : ET | (lower_metric_density j.+1 mu x < eta%:E)%E].

(** Source for [nu_boundary_density_null]: the small-density Vitali
    argument of Federer 4.2.15, pp. 411--412. Finite subfamilies give
    the strict mass deficit before applying modular lower semicontinuity. *)
Theorem nu_boundary_density_null : mu low = 0%E.
Proof.
have [hm [hr ht]] := nu_deformation_variation_laws hT hMT.
have [hmu [hru htu]] := nu_variation_total hT hMT.
have hFin : (mu setT < +oo)%E by rewrite ht.
have hmt : Mnu j.+1 T = mt%:E by rewrite fineK // ge0_fin_numE ?nu_mass_ge0.
have hmt0 : 0 <= mt by rewrite -lee_fin -hmt nu_mass_ge0.
have [K [Rs [hRs [hTK hApprox]]]] :=
  @nu_variation_data R h2 n Full hFull nu j.+1 T hT.
have hCar := @nu_deformation_variation_carried R h2 n nu j.+1 K T Rs
  hRs hT hTK hApprox hMT.
have [rho [hrho [hKr _]]] := integral_closure_common_ball K K.
pose J := B (0 : X) (rho + 3).
have hJ0 : 0 < rho + 3 by lra.
pose E := smooth_compact_carrier K.
have hE x : E x -> NX x <= rho.
  move=> hx; have h := hKr x hx.
  by change (is_true (NX (x - 0) <= rho)) in h; rewrite subr0 in h.
have hTJ : gifIn J j.+1 T.
  apply: (@federer_4_2_26_interior_integral_flat R h2 n Full hFull
    J j.+1 T hT) => x hx.
  apply: closed_ball_index_interior.
  have := hE x (norm_domain_interior_member hNX (hTK x hx)); lra.
pose W := low `&` (E `&` measure_support mu).
have hSuppNull := radon_support_complement_null hm hr.
have hGE : 0 <= gamma j.+1 by rewrite /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have hTwo : (0 : R) <= 2 by lra.
have hGB : 0 <= gamma j by rewrite /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have hc : 0 < c by rewrite /replacement_constant invr_gt0 !mulr_gt0
  ?ltr_wpDl ?ltr0n.
have hb x r : mu (metric_closed_ball x r) = (f x r)%:E.
  rewrite -(@nu_boundary_density_ball_mass_value R h2 n nu j T hT hMT x r).
  by rewrite /nu_deformation_variation /measure_pushforward inner_ball_preimage.
have hNullW : mu W = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT leNgt.
  apply/negP=> hWpos.
  have hWfin : (mu W < +oo)%E := le_lt_trans (measure_mono hm (subsetT _)) hFin.
  pose w := fine (mu W).
  have hwE : mu W = w%:E by rewrite fineK // ge0_fin_numE ?measure_nonnegative.
  have hw : 0 < w by move: hWpos; rewrite hwE lte_fin.
  have hCut : ((mt - w / 4)%:E < Mnu j.+1 T)%E.
    rewrite hmt lte_fin; lra.
  have [eps [heps hLsc]] := @federer_4_2_26_mass_lower_semicontinuous R h2 n
    Full hFull nu J j.+1 T (mt - w / 4)%:E hTJ hCut.
  pose e : R := eps / (1 + 2 * gamma j.+1 * mt).
  have hden : 0 < 1 + 2 * gamma j.+1 * mt.
    have := mulr_ge0 (mulr_ge0 hTwo hGE) hmt0; lra.
  have he : 0 < e by rewrite /e divr_gt0.
  pose t : R := e ^+ j.+1 / (2 * (1 + gamma j.+1)).
  have hGt : 0 < 2 * (1 + gamma j.+1) by lra.
  have ht0 : 0 < t by rewrite /t divr_gt0 ?exprn_gt0.
  pose rel (x : ET) (U : set ET) := exists r : R, 0 < r /\
    U = metric_closed_ball x r /\ exists Q S : C j.+1,
      splitW j.+1 (Ball x r) T Q /\ gif j.+1 S /\
      spt j.+1 Q `<=` int J /\ spt j.+1 S `<=` int J /\
      (Mnu j.+1 S <= (f x r / 4)%:E)%E /\
      (Fnu J j.+1 (S - Q) <= (2 * gamma j.+1 * e * f x r)%:E)%E.
  have hRel x U : rel x U -> centered_closed_ball_relation x U.
    by move=> [r [hr0 [-> _]]]; exists r.
  have hFine x : W x -> covering_relation_fine_at rel x.
    move=> [hx [hEx hSx]].
    apply/(covering_relation_fine_iff_small_diameter rel x).2=> d hd.
    pose d0 := Num.min (d / 3) (Num.min 1 (Num.min c^-1 (t / c))).
    have hd0 : 0 < d0.
      have hDdiv : 0 < d / 3 by rewrite divr_gt0 ?ltr0n.
      have hcInv : 0 < c^-1 by rewrite invr_gt0.
      have htDiv : 0 < t / c by rewrite divr_gt0.
      by rewrite /d0 !lt_min hDdiv hcInv htDiv ltr01.
    have [delta [/andP [hdlt hdU] hSmall]] :=
      @nu_boundary_density_small_ball R ET j.+1 mu x c d0 hm hc hd0 hx.
    have heSmall : f x delta < (c * delta) ^+ j.+1.
      by move: hSmall; rewrite hb lte_fin.
    have hDelta1 : delta < 1.
      apply: lt_le_trans hdU _; by rewrite /d0 !ge_min lexx !orbT.
    have hCd : c * delta <= 1.
      have h1 : d0 <= c^-1 by rewrite /d0 !ge_min lexx !orbT.
      rewrite -[X in _ <= X](mulfV (lt0r_neq0 hc)).
      by rewrite ler_pM2l //; exact: ltW (lt_le_trans hdU h1).
    have hCdt : c * delta <= t.
      have h1 : d0 <= t / c by rewrite /d0 !ge_min lexx !orbT.
      by rewrite mulrC -ler_pdivlMr //; exact: ltW (lt_le_trans hdU h1).
    have hCd0 : 0 <= c * delta := mulr_ge0 (ltW hc) (ltW hdlt).
    have hfm : f x delta <= t.
      apply: le_trans (ltW heSmall) (le_trans _ hCdt).
      have hPower := ler_wpM2l hCd0 (exprn_ile1 j hCd0 hCd).
      by rewrite -exprS mulr1 in hPower.
    have hGate : ((gamma j.+1)%:E * (2 * f x delta)%:E <= (e ^+ j.+1)%:E)%E.
      rewrite -EFinM lee_fin.
      apply: le_trans (ler_wpM2l hGE (ler_wpM2l hTwo hfm)) _.
      rewrite /t !mulrA ler_pdivrMr //.
      have hP := exprn_ge0 j.+1 (ltW he); nra.
    have hfPos r : 0 < r -> 0 < f x r.
      move=> hr0; rewrite -lte_fin -hb.
      pose O := [set y : ET | mdist x y < r].
      have hO : open O := metric_open_ball_open _ _.
      have hxO : O x by rewrite /O /= mdistxx.
      have hP := (@measure_support_positive_neighborhood R ET mu hm
        (measure_support mu) (measure_support_specification mu) x).1
        hSx O hO hxO.
      have hMon : (mu O <= mu (metric_closed_ball x r))%E.
        apply: (measure_mono hm) => y hy; exact: ltW hy.
      exact: (lt_le_trans hP hMon).
    have hIN : smooth_compact_carrier (B x (2 * delta)) `<=` int J.
      move=> y hy; apply: closed_ball_index_interior.
      have hTriangle := inner_norm_triangle ip (y - x) x.
      rewrite subrK in hTriangle.
      have hX := hE x hEx.
      change (is_true (NX (y - x) <= 2 * delta)) in hy.
      lra.
    have [r [/andP [hr0 hrd] hQR]] := @nu_boundary_density_local_replacement
      R h2 n nu j T hT hMT hCycle hNu x hfPos (hRect x) delta e (rho+3) 0
      hdlt he hJ0 heSmall hGate hIN.
    exists (metric_closed_ball (x : ET) r); split.
      by exists r; split=> //; split.
    apply: (@le_lt_trans _ _ (r + r)%:E).
      apply: (metric_diameter_least (extended_metric_diameter_specification _)).
      - by rewrite lee_fin; lra.
      - move=> y z hy hz; rewrite lee_fin.
        exact: metric_closed_ball_diameter_bound hy hz.
    rewrite lte_fin.
    have h1 : d0 <= d / 3 by rewrite /d0 ge_min lexx.
    lra.
  have hV := euclidean_finite_measure_centered_vitali hm
    (radon_borel_regular hm hr) hFin.
  have [D [hD [hDc [hDd hCover]]]] :=
    @vitali_relation_selection R _ mu _ hV rel W hRel hFine.
  have hWcov := null_remainder_measure_cover_bound hm hCover.
  have hWsum := @measure_indexed_cover R ET [the choiceType of set ET] mu hm
    (\bigcup_(X in D) X) D idfun hDc (fun _ h => h).
  have [F [hF hFsum]] : exists F : {fset set ET},
      (forall B, B \in F -> D B) /\ ((w / 2)%:E < \sum_(B <- F) mu B)%E.
    apply: contrapT=> hNo.
    have hBound : (nonnegative_sum D mu <= (w / 2)%:E)%E.
      apply: nonnegative_sum_least=> B hB.
      rewrite leNgt; apply/negP=> hlt; apply: hNo.
      by exists B.
    have := le_trans hWcov (le_trans hWsum hBound).
    by rewrite hwE lee_fin; lra.
  pose A := map (fun B : set ET => pre B) (enum_fset F).
  have hGeometry D' : D' \in F -> exists x r, 0 < r /\
      D' = metric_closed_ball x r /\ exists Q S : C j.+1,
      splitW j.+1 (Ball x r) T Q /\ gif j.+1 S /\
      spt j.+1 Q `<=` int J /\ spt j.+1 S `<=` int J /\
      (Mnu j.+1 S <= (f x r / 4)%:E)%E /\
      (Fnu J j.+1 (S - Q) <= (2 * gamma j.+1 * e * f x r)%:E)%E.
    move=> hD'; have [x [_ [r hr']]] := hD D' (hF D' hD').
    by exists x, r.
  have hTrace D' : D' \in F -> exists x r, pre D' = Ball x r.
    move=> hD'; have [x [r [_ [-> _]]]] := hGeometry D' hD'.
    by exists x, r; exact: inner_ball_preimage.
  have hChoose (U : set UT) : exists QS : C j.+1 * C j.+1, U \in A ->
      splitW j.+1 U T QS.1 /\ gifIn J j.+1 QS.1 /\ gifIn J j.+1 QS.2 /\
      (Mnu j.+1 QS.2 <= (fine (VV j.+1 T U) / 4)%:E)%E /\
      (Fnu J j.+1 (QS.2 - QS.1) <=
        ((2 * gamma j.+1 * e) * fine (VV j.+1 T U))%:E)%E.
    case: (pselect (U \in A))=> hU; last by exists (0,0); move=> ?.
    have /mapP [D' hD' eU] := hU.
    subst U.
    have [x [r [hr0 [eD [Q [S hData]]]]]] := hGeometry D' hD'.
    have [hQ [hS [hQC [hSC [hM hFl]]]]] := hData.
    have ePre : pre D' = Ball x r.
      by rewrite eD; exact: inner_ball_preimage.
    exists (Q, S)=> _; rewrite ePre /=.
    rewrite (@nu_boundary_density_ball_mass_value R h2 n nu j T hT hMT x r) /=.
    split=> //; split.
      exact: (@federer_4_2_26_interior_integral_flat R h2 n Full hFull
        J j.+1 Q hQ.1 hQC).
    split=> //; exact: (@federer_4_2_26_interior_integral_flat R h2 n Full
      hFull J j.+1 S hS hSC).
  have [QS hQS] := choice hChoose.
  have hAu : uniq A.
    rewrite map_inj_in_uniq ?fset_uniq //.
    by move=> D' E' _ _; exact: full_preimage_inj.
  have hAd B' D' : B' \in A -> D' \in A -> B' <> D' -> B' `&` D' = set0.
    move=> /mapP [B0 hB0 ->] /mapP [D0 hD0 ->] hB.
    have hd0 : B0 <> D0 by move=> e0; apply: hB; by rewrite e0.
    apply/seteqP; split=> // x [hx hy].
    have : (B0 `&` D0) (set_val x) by split.
    by rewrite (hDd B0 D0 (hF B0 hB0) (hF D0 hD0) hd0).
  have hAm U : U \in A -> forall P, gif j.+1 P -> (Mnu j.+1 P < +oo)%E ->
      measure_measurable (VV j.+1 P) U.
    move=> /mapP [D' hD' ->] P hP hMP.
    have [x [r ->]] := hTrace D' hD'.
    have hC : closed (Ball x r).
      apply: preimage_closed (@closed_le R r) => p _.
      exact: (@continuous_comp UT _ _ set_val (ball_distance x) p
        (@set_type_val_continuous _ _ p) (@ball_distance_continuous R n x _)).
    exact: (nu_radon_closed_measurable (nu_variation_total hP hMP).2.1
      (closed_openC hC)).
  have [P [hPJ [hPM [hPF hEq]]]] :=
    @nu_boundary_density_finite_replacement R h2 n nu j.+1 J T hTJ hMT
      (fun U => (QS U).1) (fun U => (QS U).2) (2 * gamma j.+1 * e)
      A hAu hAd hAm hQS.
  pose W' := \bigcup_(U in [set U | U \in A]) U.
  pose w' := \sum_(U <- A) fine (VV j.+1 T U).
  have eSum : \sum_(D' <- F) mu D' = w'%:E.
    rewrite /w' big_map -sumEFin; apply: eq_big_seq=> D' _ /=.
    rewrite /nu_deformation_variation /measure_pushforward fineK //.
    rewrite ge0_fin_numE ?measure_nonnegative //.
    by apply: le_lt_trans (measure_mono hmu (subsetT _)) _; rewrite htu.
  have hW'pos : w / 2 < w' by move: hFsum; rewrite eSum lte_fin.
  have hW'm : (VV j.+1 T W' <= Mnu j.+1 T)%E.
    rewrite -htu; exact: (@measure_mono R UT (VV j.+1 T) hmu W' setT
      (subsetT W')).
  have hW'le : w' <= mt by move: hW'm; rewrite hEq hmt lee_fin.
  have he' : ((2 * gamma j.+1 * e * w')%:E < eps%:E)%E.
    have heq : 2 * gamma j.+1 * e * w' = e * (2 * gamma j.+1 * w')
      by ring.
    rewrite lte_fin heq.
    have heLe : e * (2 * gamma j.+1 * w') <= e * (2 * gamma j.+1 * mt) :=
      ler_wpM2l (ltW he) (ler_wpM2l (mulr_ge0 hTwo hGE) hW'le).
    apply: (le_lt_trans heLe).
    have heQuot : e * (2 * gamma j.+1 * mt) =
        eps * (2 * gamma j.+1 * mt) / (1 + 2 * gamma j.+1 * mt).
      by rewrite /e mulrAC.
    rewrite heQuot ltr_pdivrMr //; nra.
  have hPgt := hLsc P hPJ (le_lt_trans hPF he').
  have hMeasW' : measure_measurable (VV j.+1 T) W'.
    exact: (@measure_measurable_countable_union R UT [the choiceType of set UT]
      (VV j.+1 T) hmu [set U | U \in A] idfun
      (finite_set_countable (finite_seq A)) (fun U hU => hAm U hU T hT hMT)).
  have hPartition := hMeasW' setT.
  rewrite setTI setTD hEq htu hmt in hPartition.
  have hComp : VV j.+1 T (~` W') = (mt - w')%:E.
    by rewrite EFinB hPartition addeAC subee // add0e.
  move: hPgt; rewrite ltNge=> /negP; apply.
  apply: le_trans hPM _; rewrite hComp -EFinD lee_fin.
  have hFour : (0 : R) < 4 by rewrite ltr0n.
  have hWide : w < w' * 2 by move: hW'pos; rewrite ltr_pdivrMr ?ltr0n.
  rewrite -(ler_pM2r hFour).
  have eL : (mt - w' + w' / 4) * 4 = 4 * mt - 3 * w'.
    rewrite mulrDl mulrBl (mulfVK (lt0r_neq0 hFour)); ring.
  have eR : (mt - w / 4) * 4 = 4 * mt - w.
    rewrite mulrBl (mulfVK (lt0r_neq0 hFour)); ring.
  rewrite eL eR; lra.
apply: (measure_null_subset hm _ (measure_null_union hm hNullW
  (measure_null_union hm hCar hSuppNull))).
move=> x hx; case: (pselect (E x))=> hEx; last by right; left.
case: (pselect (measure_support mu x))=> hSx; last by right; right.
by left; split=> //.
Qed.
End NuBoundaryDensityNull.
