(** Federer (1969), 4.5.15, p. 511. The radial vector is the
    weak gradient of the log-log height. Identify the boundary
    of each Lipschitz truncation as in 4.5.9, p. 487, then pass
    to the limit by 2.4.9, p. 85. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealMetricBackground ScalarNormExtendedEmbedding
  RealNormUP NormMetric NormMetricScaleContinuity NormOpenDomainLaws NormClassZeroWhole
  ExteriorGrading ExteriorMaps AlternatingPairing Bilinear Hom OneFormIdentification
  OneCovectorInterior LaplacianRadialProfile CurrentCoefficientNorms EuclideanTopCurrentMass
  CurrentSpaces CurrentDomainTransport CurrentDomainTransportDensityAction CurrentOpenDensityActionUP
  CurrentDensityUP CurrentLebesgueDensity CurrentEvaluation CurrentPointEvaluation
  CurrentBoundary CurrentTestExteriorDerivative
  NormalTopCoefficient NormalTopSlab NormalTopForms SubgraphCurrentStatement SubgraphCurrentDetermined
  SubgraphBaseBoundaryAction SubgraphVerticalContraction SubgraphGraphOrientation
  LipschitzUP MetricLocalLipschitzContinuity EuclideanSphereNull EuclideanLebesgueDimensions
  ApproximateDifferentialAffine
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness PartialFunctionUP SummableRealFunctionUP
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RealScalarOrderLimits StieltjesIntegral
  SubgraphCriticalLogProfile SubgraphCriticalRadialHeight SubgraphCriticalTruncation
  SubgraphCriticalMassIntegrability SubgraphCriticalDensityFields SubgraphCriticalActionLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalWeakGradient.
Variables (R : realType) (h2 : (1+1 : R) != 0) (j : nat).
Local Notation n := j.+2.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C q := (@current_space R h2 n setT hU q).
Local Notation D q := (@current_test_space R h2 n setT hU q).
Local Notation cv q := (@current_value R h2 n setT hU q).
Local Notation tv q := (@current_test_value R h2 n setT hU q).
Local Notation bd := (@current_boundary R h2 n m setT hU).
Local Notation dtest := (@current_test_exterior_derivative R h2 n m setT hU).
Local Notation act q := (@is_open_current_density_action R h2 n q setT hU mu).
Local Notation VN q := (@current_vector_mass R h2 n q).
Local Notation hVN q := (@current_vector_mass_real_norm R h2 n q).
Local Notation T := (@subgraph_critical_height R n).
Local Notation G := (@subgraph_critical_gradient R n).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation top := (@subgraph_critical_top_vector R j).
Local Notation B := (@subgraph_critical_gradient_contraction R h2 j).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).

Local Lemma critical_density_current q (w : X -> exterior_power X q) :
  @is_locally_integrable_current_density R h2 n q mu w ->
  exists P : C q, act q w P.
Proof.
move=> hw.
pose P := @current_lebesgue_density R h2 n q w hw.
exists (@current_domain_transport R h2 n setT hFull setT (erefl setT) hU q P).
exact: (@current_domain_transport_density_action R h2 n q setT setT hFull hU
  (erefl setT) mu w P (@current_lebesgue_density_action R h2 n q w hw)).
Qed.

Local Lemma critical_top_action_restriction (u : X -> R) (P : C n) :
  act n (fun x => u x*:top) P -> @subgraph_current_restriction R h2 n P u.
Proof.
move=> hu phi; have hi := hu phi.
have e : (fun x => pairing (u x*:top) (tv n phi x)) =
    (fun x => normal_top_coefficient phi x * u x).
  apply: funext=> x.
  by rewrite (linZ ((@pairing_bilinear R X R^o n).1 _))
    /subgraph_critical_top_vector subgraph_current_coefficient_pairing mulrC.
by rewrite e in hi.
Qed.

Local Lemma critical_truncation_top_density (a : R) : 0 < a ->
  @is_locally_integrable_current_density R h2 n n mu
    (fun x => subgraph_critical_truncation a x*:top).
Proof.
move=> ha.
pose f := @subgraph_critical_truncation R n a.
have hLip := @subgraph_critical_truncation_lipschitz R n a ha.
have hF := metric_local_lipschitz_continuous_whole hLip.
apply: (@continuous_current_density_integrable R h2 n n).
apply: (@norm_continuous_whole_class_zero R X (exterior_power X n) N (VN n) hN (hVN n)).
move=> x.
have hReal := continuous_comp (hF x) (@scalar_norm_real_identity_continuous R (f x)).
exact: (continuous_comp hReal (@real_norm_metric_scalar_orbit_continuous
  R (exterior_power X n) (VN n) (hVN n) top (f x))).
Qed.

Local Lemma critical_truncation_boundary_action (a : R) (ha : 0 < a < k)
    (P : C n) (psi : D m) :
  @subgraph_current_restriction R h2 n P (@subgraph_critical_truncation R n a) ->
  is_measure_integral mu (real_total_integrand
    (fun x => pairing (B (if a < N x < k then G x else 0)) (tv m psi x)))
    (- cv m (bd P) psi)%:E.
Proof.
move=> hRes.
pose f := @subgraph_critical_truncation R n a.
have hLip := @subgraph_critical_truncation_lipschitz R n a (andP ha).1.
have hI := @subgraph_lipschitz_boundary_density_action R h2 m f hLip P hRes psi.
have hNull (r : R) (hr : 0 < r) :
    measure_almost_everywhere mu (~` [set x : X | N x = r]).
  by rewrite /measure_almost_everywhere setCK; exact: euclidean_sphere_null.
have hk : 0 < k := (andP (@subgraph_critical_log_radius_range R)).1.
have hAE := @measure_almost_everywhere_and R X mu hm _ _
  (hNull a (andP ha).1) (hNull k hk).
apply: (@measure_integral_almost_equal R X mu hm _ _ _ hI).
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAE)=> x [hxa hxk].
have haNe : N x != a by apply/eqP.
have hkNe : N x != k by apply/eqP.
have hD := @subgraph_critical_truncation_differential R n a x ha haNe hkNe.
have hProj := @subgraph_vertical_projection_value R h2 m f x _ hD.
exists (pairing (B (if a < N x < k then G x else 0)) (tv m psi x))%:E.
rewrite !real_total_integrand_graph.
by rewrite hProj /subgraph_critical_gradient_contraction.
Qed.

(** Source for [subgraph_critical_weak_gradient]: the density T and
    its actual weak derivative in Federer 4.5.15, p. 511.
    The truncations are constant on the shrinking inner balls,
    agree with the original height on their complement, and
    differentiate to the original G there. The 4.5.9 boundary
    formula on p. 487 fixes the sign. *)
Theorem subgraph_critical_weak_gradient :
  exists P : C n, exists Q : C m,
    @subgraph_current_restriction R h2 n P T /\
    act n (fun x => T x*:top) P /\
    act m (fun x => B (G x)) Q /\ bd P = - Q.
Proof.
have hT := @subgraph_critical_height_density_integrable R h2 j T
  (@subgraph_critical_height_summable R j) (@subgraph_critical_height_nonnegative R n).
have [P hP] := @critical_density_current n _ hT.
have hG := @subgraph_critical_gradient_cut_density_integrable R h2 j 0 (lexx 0).
have eG : (fun x => B (if 0 < N x < k then G x else 0)) = (fun x => B (G x)).
  apply: funext=> x; rewrite /subgraph_critical_gradient.
  by case hBand : (0 < N x < k); rewrite ?hBand.
rewrite eG in hG.
have [Q hQ] := @critical_density_current m _ hG.
have hPRes := critical_top_action_restriction hP.
exists P,Q; split=> //; split=> //; split=> //.
pose a i := k*(i.+2%:R)^-1.
pose u i := @subgraph_critical_truncation R n (a i).
pose w i x := B (if a i < N x < k then G x else 0).
have hk : 0 < k := (andP (@subgraph_critical_log_radius_range R)).1.
have ha i : 0 < a i < k.
  have hInv : (i.+2%:R : R)^-1 < 1 by rewrite invf_lt1 ?ltr1n // ltr0n.
  apply/andP; split; first by rewrite /a mulr_gt0 // invr_gt0 ltr0n.
  by rewrite /a -{2}(mulr1 k) (ltr_pM2l hk).
have hApproxTop i : exists P' : C n, act n (fun x => u i x*:top) P'.
  exact: (@critical_density_current n _ (critical_truncation_top_density (andP (ha i)).1)).
have hApproxGrad i : exists Q' : C m, act m (w i) Q'.
  exact: (@critical_density_current m _ (@subgraph_critical_gradient_cut_density_integrable
    R h2 j (a i) (ltW (andP (ha i)).1))).
have [Ps hPs] := choice hApproxTop.
have [Qs hQs] := choice hApproxGrad.
have hAE0 : measure_almost_everywhere mu (~` [set (0 : X)]).
  by rewrite /measure_almost_everywhere setCK; exact: positive_euclidean_singleton_null.
have hRad x : ~ [set (0 : X)] x -> 0 < N x.
  move=> hx; rewrite (@real_norm_positive R X N hN.1 hN.2).
  by apply/eqP.
have hSmall x : 0 < N x -> exists I : nat, forall i, (I <= i)%N -> a i < N x.
  move=> hr.
  have [I hI] := @uniform_mesh_small R 0 k (N x) (ltW hk) hr.
  exists I=> i hi.
  have hh := hI i.+1 (leq_trans hi (leqnSn i)); by rewrite subr0 in hh.
have hTopBound i : measure_almost_everywhere mu [set x | VN n (u i x*:top) <= T x].
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAE0)=> x hx.
  have [hu hU'] := andP (@subgraph_critical_truncation_bound R n (a i) x
    (andP (ha i)).1 (hRad x hx)).
  change (is_true (VN n (u i x*:top) <= T x)).
  by rewrite (real_seminorm_scale (hVN n).1) /subgraph_critical_top_vector
    euclidean_top_current_vector_mass_one mulr1 (ger0_norm hu).
have hGradBound i : measure_almost_everywhere mu [set x | VN m (w i x) <= N (G x)].
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
  change (is_true (VN m (w i x) <= N (G x))).
  rewrite /w subgraph_critical_gradient_contraction_mass.
  case: ifP=> // _; by rewrite inner_norm0; exact: inner_norm_nonnegative.
have hTopEq : measure_almost_everywhere mu
    [set x | exists I : nat, forall i, (I <= i)%N -> u i x*:top = T x*:top].
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAE0)=> x hx.
  have [I hI] := hSmall x (hRad x hx).
  exists I=> i hi.
  by rewrite /u (@subgraph_critical_truncation_value R n (a i) x (andP (ha i)).1 (ltW (hI i hi))).
have hGradEq : measure_almost_everywhere mu
    [set x | exists I : nat, forall i, (I <= i)%N -> w i x = B (G x)].
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAE0)=> x hx.
  have [I hI] := hSmall x (hRad x hx).
  exists I=> i hi.
  by rewrite /w (hI i hi) /= /subgraph_critical_gradient (hRad x hx) /=; case: (N x < k).
apply: (@current_values_extensional R h2 n m setT hU)=> psi.
have hTop := @subgraph_critical_density_action_limit R h2 n n
  (fun i x => u i x*:top) (fun x => T x*:top) T (dtest psi)
  (fun i => cv n (Ps i) (dtest psi)) (cv n P (dtest psi))
  (@subgraph_critical_height_summable R j) hTopBound hTopEq
  (fun i => hPs i (dtest psi)) (hP (dtest psi)).
have hGrad := @subgraph_critical_density_action_limit R h2 n m
  w (fun x => B (G x)) (fun x => N (G x)) psi
  (fun i => cv m (Qs i) psi) (cv m Q psi)
  (@subgraph_critical_gradient_summable R j) hGradBound hGradEq
  (fun i => hQs i psi) (hQ psi).
have hEach i : cv m (Qs i) psi = - cv n (Ps i) (dtest psi).
  have hi := critical_truncation_boundary_action (ha i) psi (critical_top_action_restriction (hPs i)).
  rewrite current_boundary_evaluation in hi.
  exact: (EFin_inj (measure_integral_unique (hQs i psi) hi)).
have hNeg := @real_scalar_order_limit R (fun i => cv n (Ps i) (dtest psi))
  (cv n P (dtest psi)) (-1) hTop.
have eSeq : (fun i => (cv m (Qs i) psi)%:E) =
    (fun i => (-1*cv n (Ps i) (dtest psi))%:E).
  by apply: funext=> i; rewrite hEach mulN1r.
rewrite eSeq in hGrad.
have hEnd := EFin_inj (extended_order_limit_unique hGrad hNeg).
rewrite mulN1r in hEnd.
rewrite current_boundary_evaluation current_value_negate.
by rewrite hEnd opprK.
Qed.
End SubgraphCriticalWeakGradient.
