(** Federer (1969), 4.3.17(2), p. 457. At zero upper density,
    a rescaled closed ball cut is a rectifiable residual of
    arbitrarily small mass in every fixed relatively compact
    neighbourhood of 4.3.16, pp. 455–456. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness MetricOpenShrinking MetricClosedBalls
  TopDifferentialJetFamily InnerMetric EuclideanDistributionMeasureContext
  CurrentSpaces CurrentMassSealed
  CurrentFiniteMassRepresentation CurrentSupportLinearUnion
  CurrentWholeSupportClosed CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  MetricDensities MetricDensityNumericalBounds MetricDensityZero
  MetricDensityZeroPowerMass
  MeasureRestriction PartialFunctionUP
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentTangentLocalMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentZeroDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation LocalRect :=
  (@is_locally_rectifiable_current R h2 n Full hFull m).
Local Notation Rep :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m Full hFull T hT).
Variable b : X.
Local Notation Rescale r hr T := (@current_tangent_rescale R h2 n m b r hr T).

(** Source for [current_tangent_centre_distance]: the metric
    closed ball of 2.10.19 is centred at the original point b.
    Its distance is the Euclidean norm used by 4.3.17. *)
Local Lemma current_tangent_centre_distance x :
  mdist (b : XT) (x : XT) = NX (x - b).
Proof.
by rewrite real_norm_metric_distanceE
  (@real_seminorm_subtract R X NX hNX.1 b x).
Qed.

(** Source for [federer_4_3_17_2]: the zero-density clause of
    4.3.17, p. 457. The cut near b gives the residual in 4.3.16.
    The filling can be the zero current. *)
Theorem federer_4_3_17_2 (T : C) (hT : Rep T) :
  LocalRect T -> ~ (0 < upper_metric_density m (Gamma T hT) (b : XT))%E ->
  @is_current_local_flat_limit_at_infinity R h2 n m (fun r hr => Rescale r hr T)
    0.
Proof.
move=> hTR hZero W hW hWK delta hDelta.
have [S [hSR hNear]] := @hTR b Logic.I.
have hS := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hSR).2.
have hOpen := closed_openC
  (@current_whole_support_closed R h2 n m hFull (T - S)).
have [v [hv hvB]] := @metric_open_contains_closed_ball R XT
  (~` spt (T - S)) b hOpen hNear.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
have hWI : @compact IT (closure W).
  have hC := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hWK.
  by rewrite image_id in hC.
have [c hc] := @compact_norm_bounded R n (closure W) hWI.
pose a := Num.max 1 c + 1.
have ha : 0 < a.
  have h1 : 1 <= Num.max 1 c by rewrite le_max lexx.
  rewrite /a; lra.
have hWa x : W x -> NX x < a.
  move=> hx.
  have hxc := hc x (@subset_closure XT W x hx).
  have h1 : c <= Num.max 1 c by rewrite le_max lexx ?orbT.
  rewrite /a; lra.
have hMu := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
have hTheta : upper_metric_density m (Gamma T hT) (b : XT) = 0%E.
  apply/eqP; rewrite eq_le.
  have hPos := (@metric_densities_nonnegative R XT m (Gamma T hT)
    b hMu).2.
  rewrite hPos andbT leNgt; exact/negP.
have hd := (@metric_density_zero_iff_upper_zero R XT m (Gamma T hT)
  b hMu).2 hTheta.
have hDfull : measure_restrict (Gamma T hT) setT = Gamma T hT.
  by apply: funext=> A; rewrite /measure_restrict setTI.
have hd' : partial_function_graph
    (metric_density m (measure_restrict (Gamma T hT) setT)) b 0%E.
  by rewrite hDfull.
pose k := a ^+ m.
have hk : 0 < k by rewrite /k exprn_gt0.
pose eta := (delta / 2) / k.
have heta : 0 < eta by rewrite /eta !divr_gt0 ?ltr0n.
have [d [hd0 hSmall]] := @metric_zero_density_small_power_mass R XT
  m (Gamma T hT) setT b hMu hd' eta heta.
pose q := Num.min v d.
have hq : 0 < q by rewrite /q lt_min hv hd0.
have hqv : q <= v by rewrite /q ge_min lexx.
have hqd : q <= d by rewrite /q ge_min lexx ?orbT.
pose L := a / q + 1.
have hL : 0 < L by rewrite /L addr_gt0 ?ltr01 ?divr_gt0.
exists L; split; first exact hL.
move=> r hr hLr.
pose s := a / r.
have hs : 0 < s := divr_gt0 ha hr.
have hsq : s <= q.
  have h1 : a / q <= L by rewrite /L lerDl ler01.
  have h2' := le_trans h1 hLr.
  by move: h2'; rewrite (ler_pdivrMr _ _ hq) /s
    (ler_pdivrMr _ _ hr) mulrC.
pose A := metric_closed_ball (b : XT) s.
pose V : set XT := [set x | mdist (b : XT) x < s].
have hV : open V := @metric_open_ball_open R XT b s.
have hVA : V `<=` A by move=> x hx; exact: ltW hx.
have hAD : A `<=` ~` spt (T - S).
  move=> x hx; apply: hvB.
  exact: le_trans hx (le_trans hsq hqv).
have [Q [hQR [eQ hCut]]] := @current_tangent_rectifiable_closed_cut R h2 n m
  hFull S hS A V hSR (@metric_closed_ball_closed R XT b s) hV hVA.
have hsr : 0 < s <= d by apply/andP; split; [exact hs|exact: le_trans hsq hqd].
have hMass0 := hSmall s hsr.
rewrite setTI in hMass0.
have hMass : (M Q <= (eta * s ^+ m)%:E)%E.
  rewrite eQ (@current_tangent_germ_variation R h2 n m hFull
    T S hT hS A hAD).
  exact hMass0.
have hScaled : (M (Rescale r hr Q) < delta%:E)%E.
  apply: le_lt_trans
    (@current_tangent_rescale_rectifiable_mass R h2 n m b r hr Q hQR) _.
  have hR : (0 <= (r ^+ m)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
  apply: le_lt_trans (lee_wpmul2l hR hMass) _.
  rewrite -EFinM lte_fin mulrCA -exprMn /s [r * (a / r)]mulrC.
  rewrite divfK ?gt_eqF // -/k /eta divfK ?gt_eqF //.
  lra.
have hLocal : spt (T - Q) `<=` ~` V.
  have e : T - Q = (T - S) + (S - Q) by rewrite addrA subrK.
  rewrite e.
  have hSupport := @current_support_linear_union R h2 n m Full hFull 1
    (T - S) (S - Q).
  rewrite scale1r in hSupport.
  move=> x hx hVx; case: (hSupport x hx)=> hX.
  - exact: (hAD x (hVA x hVx) hX).
  exact: (hCut x hX hVx).
rewrite subr0.
apply: (@current_local_flat_near_rectifiable R h2 n m W delta
  (Rescale r hr T) (Rescale r hr Q)
  (@current_tangent_rescale_rectifiable R h2 n m b r hr Q hQR) hScaled).
rewrite -current_tangent_rescale_sub => y hy hyW.
have [x hx e] := @current_tangent_rescale_support R h2 n m b r hr (T - Q) y hy.
apply: (hLocal x hx).
change (mdist (b : XT) (x : XT) < a / r).
rewrite current_tangent_centre_distance (ltr_pdivlMr _ _ hr) mulrC.
have hY := hWa y hyW.
by move: hY; rewrite -e inner_normZ (ger0_norm (ltW hr)).
Qed.
(** Source for [federer_4_3_17_2_locally_rectifiable]: the original
    class assumption of 4.3.17 determines the witness for variation. *)
Corollary federer_4_3_17_2_locally_rectifiable (T : C) (hTR : LocalRect T) :
  let hT := @current_tangent_locally_rectifiable_representable R h2 n m
    hFull T hTR in
  ~ (0 < upper_metric_density m (Gamma T hT) (b : XT))%E ->
  @is_current_local_flat_limit_at_infinity R h2 n m (fun r hr => Rescale r hr T)
    0.
Proof. exact: federer_4_3_17_2 hTR. Qed.
End CurrentTangentZeroDensity.
