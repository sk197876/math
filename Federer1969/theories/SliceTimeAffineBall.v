(** Federer (1969), 4.3.9 (3), p. 446: apply the
    smooth variation estimate to the affine endpoint
    approximations. On a closed ball, uniform convergence
    places the approximating preimages in slightly larger
    preimages for the original homotopy. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm InnerNormInequalities HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockLinearMaps EuclideanBlockCoordinates
  EuclideanHomOperator AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentCartesianDomain CurrentHomotopyUP CurrentHomotopyDomain CurrentCompactTimeCylinder
  CurrentFlatTimeCylinder CurrentAffineHomotopySealed CurrentAffineHomotopyLocalLipschitz
  CurrentMapDifferential CurrentSmoothApproximationUP CurrentDegreeTransport CurrentMassDegreeTransport
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentRadonSupport FlatCurrentsUP FlatCurrentFinite SmoothCompactSet CurrentFlatNorm CurrentFlatFiniteArithmetic
  CurrentFlatSequenceLimitUP CurrentFlatSequenceLimits CurrentWeakSequenceLimit CurrentMassWeakLowerLimit
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDerivationContext
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic FiniteMeasureBoundedNorm
  MetricClosedBalls ClosedBallMeasureContinuity TopologicalBorel
  LipschitzUP MapSliceTopAction MapSliceBallForm MapSliceImage MapSliceCurrent
  MapSliceContinuity MapSliceSmoothLimit SliceTimeProducts
  SliceTimeDegreeTransport SliceTimeProductMeasures SliceTimeAffineBounds SliceTimeAffineMeasure
  SliceTimeVariation SliceTimeWeightIntegration SliceTimeProjectionLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeAffineBall.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j p m : nat.
Hypothesis e : m = (j+p)%N.
Local Notation n := (j.+1).
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R N.+1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R N.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA := (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation CT := (current_domain R N.+1 V).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation tcoord z := (@euclidean_one_project R (@euclidean_first_block_map R 1 N z)).
Local Notation E := (@euclidean_last_injection_map R 1 N).
Local Notation v := (@euclidean_first_injection_map R 1 N (@euclidean_one_embed R 1)).
Local Notation CX d := (@current_space R h2 N U hU d).
Local Notation ZFlat d := (@is_flat_current R h2 N.+1 d V hV).
Local Notation MZ d := (@CurrentMass.value R h2 N.+1 d V hV).
Local Notation MX d := (@CurrentMass.value R h2 N d U hU).
Local Notation repZ d := (@is_integration_representable_current R h2 N.+1 d V hV).
Local Notation CMass := (@current_form_comass R h2 n n).
Local Notation hCMass := (@current_form_comass_real_norm R h2 n n).
Local Notation Osp := (@euclidean_operator_norm R N n).
Local Notation H f g := (@CurrentAffineHomotopy.value R N n f g).
Variable K : smooth_compact_set hNX U.
Variable T : CX m.
Hypothesis hTK : @is_flat_current_supported_in R h2 N m U hU K T.
Hypothesis hTFin : (MX m T < +oo)%E.
Local Notation KC := (@current_compact_time_cylinder R N setT U (slice_time_full_interval R) K).
Local Notation FK := (@current_flat_norm R h2 N.+1 p V hV KC).
Local Notation Spt := (@current_support R h2 N.+1 V hV p).
Local Notation Push S hS := (@slice_time_projected_current R h2 N U hU p S hS).
Let hTF : @is_flat_current R h2 N m U hU T := ex_intro _ K hTK.
Local Notation P0 := (slice_time_product T).
Local Notation eP := (slice_time_product_slice_degree e).
Local Notation P := (@current_degree_transport R h2 N.+1 V hV m.+1 (p+n) eP P0).
Let hP0Fin := @slice_time_product_finite_mass R h2 N m U hU T hTFin.
Let hP0Rep := @current_finite_mass_representation R h2 N.+1 m.+1 V hV P0 hP0Fin.
Let hPFin : (MZ (p+n) P < +oo)%E.
Proof. by rewrite current_mass_degree_transport. Qed.
Let hPRep := @current_finite_mass_representation R h2 N.+1 (p+n) V hV P hPFin.
Let hPF := @slice_time_flat_transport R h2 N.+1 V hV m.+1 (p+n) eP P0
  (@slice_time_product_flat R h2 N U hU m T hTF).
Local Notation mu := (@NormalisedCurrent.measure R h2 N.+1 (p+n) V hV P hPRep).
Local Notation mu0 := (@NormalisedCurrent.measure R h2 N.+1 m.+1 V hV P0 hP0Rep).
Let hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N.+1 (p+n) V hV P hPRep).
Let hm := distribution_representation_measure hBase.
Variables f g : X -> Y.
Hypotheses (hF : @is_locally_metric_lipschitz R XT YT U f)
  (hG : @is_locally_metric_lipschitz R XT YT U g).
Variable L : R.
Hypotheses (hLKf : @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) f L)
  (hLKg : @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) g L).
Local Notation h := (H f g).
Let hL := @current_affine_homotopy_locally_lipschitz R N n f g setT
  (slice_time_full_interval R) U hU hF hG.
Local Notation Mu := (@slice_time_affine_measure R h2 N n m j U hU T hTFin f g L).
Local Notation Ball y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation phi y r := (@map_slice_ball_form R h2 n y r).
Local Notation S u hu y r :=
  (@map_slice_form_contraction R h2 N.+1 n p V hV u hu P hPF (phi y r)).
Local Notation hSF u hu y r :=
  (@slice_time_contraction_supported_flat R h2 N j p m e U hU u hu T hTF
    (phi y r) (@map_slice_ball_form_baire R h2 n y r)).
Local Notation Q u hu y r := (Push (S u hu y r) (hSF u hu y r)).

(** Source for [slice_time_affine_ball_mass]: the mass comparison
    in Federer 4.3.9 (3), p. 446, applied before dividing by the
    ball volume. The limiting argument uses the smooth comparison
    of 4.3.9 (2), the convergence assertion of 4.3.1, p. 437,
    and the right-continuity of the closed-ball measures
    from 2.1.3(5), p. 55. *)
Lemma slice_time_affine_ball_mass (y : Y) (r : R) :
  0 <= r -> (MX p (Q h hL y r) <= Mu (Ball y r))%E.
Proof.
move=> hr.
have hL0 := hLKf.1.
have hPower : 0 <= L^+j := exprn_ge0 j hL0.
have hMeasure := @slice_time_affine_measure_derivation R h2 N n m j U hU
  K T hTK hTFin f g hF hG L hL0.
have hMu := derivation_measure_law hMeasure.
have hMuFin := @slice_time_affine_measure_finite R h2 N n m j U hU K T hTK
  hTFin f g hF hG L hL0.
have hP0K := @flat_current_time_cylinder R h2 N m setT U (slice_time_full_interval R) hU K T hTK.
have hPK := @slice_time_flat_transport_supported R h2 N.+1 V hV m.+1 (p+n)
  eP KC P0 hP0K.
have hSupport := @flat_current_supported_support R h2 N.+1 (p+n) V hV KC P hPK.
pose hPhi := @map_slice_ball_form_baire R h2 n y r.
have hSpt u hu : Spt (S u hu y r) `<=` smooth_compact_carrier KC.
  have hK := @federer_4_3_1_flat R h2 N.+1 n V hV u hu p KC P hPF (phi y r) hPhi hPK.
  exact: (@flat_current_supported_support R h2 N.+1 p V hV KC (S u hu y r) hK).
(* Federer 2.10.43, p. 201, and 4.1.2, pp. 346–347,
   give the exact endpoint bound under smoothing. *)
have [a [b [hClass [hBounds [hTail hApprox]]]]] :=
  @slice_time_affine_smooth_approximation R N n U hU K f g L hF hG hLKf hLKg.
pose hi i := H (a i) (b i).
have hhi i : norm_class_all_orders hNZ hNY V (hi i).
  exact: current_smooth_approximation_class hApprox i.
pose hLi i := @map_slice_smooth_local_lipschitz R N.+1 n V (hi i) (hhi i).
have hUniform eps : 0 < eps -> exists J : nat, forall i, (J<=i)%N ->
    forall z, smooth_compact_carrier KC z -> NY (hi i z-h z) <= eps.
  move=> heps; have [J hJ] := current_smooth_approximation_uniform hApprox heps.
  by exists J=> i hiJ z hz; apply: ltW; exact: hJ i hiJ z hz.
have [C [_ hC]] := current_smooth_approximation_bound hApprox.
have hSource := @federer_4_3_1_smooth_limit R h2 N.+1 j p V hV h hL KC
  P hPK hPF (phi y r) hi hhi hPhi hUniform (ex_intro _ C hC).
have hFlatSeq : @is_current_flat_sequence_limit R h2 N.+1 p V hV KC
    (fun i => S (hi i) (hLi i) y r) (S h hL y r).
  move=> eps heps; have [J hJ] := hSource eps heps.
  exists J=> i hiJ.
  have hDistance := hJ i hiJ.
  have hs : (FK (S (hi i) (hLi i) y r-S h hL y r) < +oo)%E := lt_trans hDistance (ltry _).
  have hDifference : S h hL y r-S (hi i) (hLi i) y r =
      -(S (hi i) (hLi i) y r-S h hL y r) by rewrite opprB.
  by rewrite hDifference (current_flat_finite_negate hs).
have hWeakSource := @current_flat_sequence_limit_weak R h2 N.+1 p V hV KC
  (fun i => S (hi i) (hLi i) y r) (S h hL y r) hFlatSeq.
have hWeak := @slice_time_projection_weak_sequence R h2 N p U hU KC
  (fun i => S (hi i) (hLi i) y r) (S h hL y r)
  (fun i => hSF (hi i) (hLi i) y r) (hSF h hL y r)
  (fun i => hSpt (hi i) (hLi i)) (hSpt h hL) hWeakSource.
have hMuEq := (@slice_time_normalised_transport R h2 N.+1 V hV m.+1 (p+n) eP
  P0 hP0Rep hPRep).1.
have [d [hd hMass]] := @current_finite_mass_value R h2 N.+1 (p+n) V hV P hPFin.
have hTotal : mu setT = d%:E.
  by rewrite -(@current_represented_mass_total R h2 N.+1 (p+n) V hV P hPRep).
have hCarried : measure_almost_everywhere mu
    [set z : CT | smooth_compact_carrier KC (set_val z)].
  apply: (measure_almost_everywhere_mono hm _
    (@current_radon_outside_support_null R h2 N.+1 (p+n) V hV P hPRep)).
  by move=> z hz; exact: hSupport _ hz.
apply/lee_addgt0Pr=> eps heps.
have hBFin : (Mu (Ball y r) < +oo)%E.
  exact: le_lt_trans (measure_mono hMu (subsetT (Ball y r))) hMuFin.
have hBnum : Mu (Ball y r) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hMu _)); exact: hBFin.
have hBstrict : (Mu (Ball y r) < Mu (Ball y r)+(eps/2)%:E)%E.
  rewrite -(fineK hBnum) -EFinD lte_fin ltrDl.
  by rewrite divr_gt0.
(* Closed balls decrease from the outside, Federer 2.1.3(5), p. 55. *)
have [delta [hDelta hLarger]] := @closed_ball_mass_right_neighbourhood
  R [the metricType R of YT] Mu y r _ hMeasure hr hBstrict.
pose B := Ball y (r+delta).
have hBorel : borel_set B := closed_borel_set
  (@metric_closed_ball_closed R [the metricType R of YT] y (r + delta)).
have hB'Fin : (Mu B < +oo)%E.
  exact: le_lt_trans (measure_mono hMu (subsetT B)) hMuFin.
have hB'num : Mu B \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hMu _)); exact: hB'Fin.
pose c := fine (Mu B).
have hc : Mu B = c%:E by rewrite /c fineK.
pose weight z := NY (g (q z)-f (q z))*L^+j.
pose wB (z : CT) := if pselect (B (h (set_val z))) then weight (set_val z) else 0.
have hIntB := @slice_time_affine_measure_characteristic R h2 N n m j U hU T hTFin
  f g hF hG L hL0 B hBorel.
have hRealB : is_measure_integral mu (real_total_integrand wB) c%:E.
  by rewrite hMuEq -hc; exact: hIntB.
pose eta := eps / (4 * (L^+j * d + 1)).
have hEta : 0 < eta by rewrite /eta divr_gt0 //; have := mulr_ge0 hPower hd; nra.
have hBudget : (2 * eta * L^+j) * d <= eps / 2.
  have hPos := mulr_ge0 hPower hd.
  have hDen : 0 < 4 * (L^+j * d + 1) by nra.
  have hE : eta * (4 * (L^+j * d + 1)) = eps by rewrite /eta divfK // gt_eqF.
  nra.
have [I hI] := hTail eta hEta.
have [J hJ] := hUniform delta hDelta.
pose surplus := 2*eta*L^+j.
have hSurplus : 0 <= surplus.
  exact: mulr_ge0 (mulr_ge0 (ler0n R 2) (ltW hEta)) hPower.
have hConst : is_measure_integral mu (real_total_integrand (fun _ : CT => surplus)) (surplus * d)%:E.
  have hRaw := @finite_measure_constant_integral R CT mu hm d surplus hTotal.
  apply: (@measure_integral_graph_equivalent R CT mu _ _ _ _ hRaw)=> x y'.
  exact: iff_sym (real_total_integrand_graph (fun _ : CT => surplus) x y').
have hMajorant := @real_total_integral_add R CT mu hm wB (fun _ => surplus)
  c (surplus * d) hRealB hConst.
have hBoundsMass i : (maxn I J <= i)%N -> (MX p (Q (hi i) (hLi i) y r) <= (c + surplus * d)%:E)%E.
  move=> hiI.
  have hMi : measure_almost_everywhere mu [set z : CT |
      @slice_time_coarse_weight R h2 N j U (hi i) (phi y r) (set_val z) <= wB z+surplus].
    apply: (measure_almost_everywhere_mono hm _ hCarried)=> z hz.
    pose z0 := set_val z.
    have [ht hx] : (0 <= tcoord z0 <= 1) /\ smooth_compact_carrier K (q z0) := hz.
    have hxU := smooth_compact_in_domain K (q z0) hx.
    have [hVel [hSp _]] := @slice_time_affine_partial_bounds R N n U hU
      (a i) (b i) L (hClass i).1 (hClass i).2 (hBounds i).1 (hBounds i).2 z0 ht hxU.
    have hPoint := hJ i (leq_trans (leq_maxr I J) hiI) z0 hz.
    have [hAE hBE] := hI i (leq_trans (leq_maxl I J) hiI) (q z0) hx.
    have hErr : NY (b i (q z0)-a i (q z0)) <= NY (g (q z0)-f (q z0))+2*eta.
      set x := q z0 in hAE hBE *.
      have hSpace : (g x-f x)+(f x-a i x) = g x-a i x by rewrite addrA subrK.
      have -> : b i x-a i x = (b i x-g x) + ((g x-f x)+(f x-a i x)).
        by rewrite hSpace addrA subrK.
      have hN1 := inner_norm_triangle (@euclidean_inner_productP R n)
        (b i x-g x) ((g x-f x)+(f x-a i x)).
      have hN2 := inner_norm_triangle (@euclidean_inner_productP R n) (g x-f x) (f x-a i x).
      rewrite (real_seminorm_subtract hNY.1 (f x) (a i x)) in hN2.
      lra.
    change (@slice_time_coarse_weight R h2 N j U (hi i) (phi y r) z0 <= wB z + surplus).
    rewrite /slice_time_coarse_weight hVel /map_slice_ball_form.
    case: pselect=> hBall; last first.
      rewrite (real_seminorm_zero hCMass.1) mulr0 mul0r.
      apply: addr_ge0; last exact: hSurplus.
      rewrite /wB; case: (pselect (B (h (set_val z))))=> hChoice; last exact: lexx.
      exact: mulr_ge0 (inner_norm_nonnegative (@euclidean_inner_productP R n) _) hPower.
    have hIn : B (h z0).
      change (mdist (y : YT) (h z0 : YT) <= r + delta).
      have hCenter : mdist (y : YT) (hi i z0 : YT) <= r := hBall.
      have hClose : mdist (hi i z0 : YT) (h z0 : YT) <= delta := hPoint.
      apply: (le_trans (metric_triangle (y : YT) (hi i z0 : YT) (h z0 : YT))).
      exact (lerD hCenter hClose).
    have hRewrite : wB z = weight z0.
      rewrite /wB; case: (pselect (B (h (set_val z))))=> hChoice; first by [].
      by exfalso; exact: hChoice hIn.
    rewrite hRewrite.
    have hVel0 := inner_norm_nonnegative (@euclidean_inner_productP R n) (b i (q z0)-a i (q z0)).
    pose spatial := hom_comp (@current_map_differential R N.+1 n V (hi i) z0) E.
    have hOp0 : 0 <= Osp spatial :=
      real_seminorm_nonnegative (@euclidean_operator_norm_is_norm R N n).1 spatial.
    have hOpBound : Osp spatial <= L := hSp.
    have hVolume0 := real_seminorm_nonnegative hCMass.1 (map_slice_volume_form h2 n).
    have hD1 := ler_wpM2l hVel0 (@map_slice_volume_form_comass R h2 n).
    rewrite mulr1 in hD1.
    have hD2 : (Osp spatial)^+j <= L^+j := lerXn2r j hOp0 hL0 hOpBound.
    have hD3 := ler_pM (mulr_ge0 hVel0 hVolume0)
      (exprn_ge0 j hOp0) hD1 hD2.
    have hEnd := ler_wpM2r hPower hErr.
    rewrite mulrDl in hEnd.
    exact (le_trans hD3 hEnd).
  refine (@slice_time_smooth_projected_mass_majorant R h2 N j p m e U hU
    (hi i) (hLi i) (hhi i) T hTF hTFin (phi y r) hPhi
      (fun z => wB z + surplus) (c + surplus * d) _ _).
  - match goal with
    | |- context [@NormalisedCurrent.measure _ _ _ _ _ _ _ ?hR] =>
      rewrite (Prop_irrelevance hR hPRep)
    end.
    exact: hMi.
  match goal with
  | |- context [@NormalisedCurrent.measure _ _ _ _ _ _ _ ?hR] =>
    rewrite (Prop_irrelevance hR hPRep)
  end.
  exact: hMajorant.
(* Mass is lower semicontinuous on the spatial tests,
   Federer 4.1.5, p. 350. *)
apply: (le_trans (@current_mass_weak_closed_bound R h2 N p U hU
  (fun i=>Q (hi i) (hLi i) y r) (Q h hL y r) (c + surplus * d)%:E (maxn I J) hWeak hBoundsMass)).
have hLarger' : c < fine (Mu (Ball y r)) + eps/2.
  change (is_true (Mu B < Mu (Ball y r)+(eps/2)%:E)%E) in hLarger.
  by move: hLarger; rewrite hc -(fineK hBnum) -EFinD lte_fin.
rewrite -(fineK hBnum) -EFinD lee_fin.
change (is_true (c + (2 * eta * L^+j) * d <= fine (Mu (Ball y r)) + eps)).
lra.
Qed.
End SliceTimeAffineBall.
