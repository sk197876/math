(** Federer (1969), 5.2.3, pp. 536–537: the local
    nonhomogeneous estimate of the gradient follows by
    testing with the two actual cutoff products. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP NormClassZeroArithmetic
  NormClassZeroScalarProduct NormRegularity NormClassZeroTopology NormClassHigherDerivative
  NormDifferentialUP
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions HomSpaceNormTopology
  RealMetricBackground ScalarNormExtendedEmbedding BorelFunctionBasic
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP RestrictedFunctionMeasurability PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages PartialSmoothingConvolutionUP
  SummableRealFunctionUP ExtendedPositivePower RealPowerNaturalHausdorff
  CompactSupportFunctionUP SmoothCompactSet CoveringFamilyUP MetricClosedBalls
  BorelRegularMeasureUP EllipticL2 EllipticL2SquaredIntegral EllipticSystemForms
  EllipticLocalMeasurability EllipticTestGradient EllipticRadiusCutoff
  EllipticClassOneWeakSystems EllipticClassOneTestSupport EllipticWeakCutoffTests EllipticWeakCutoffEnergy
  EllipticWeakCutoffBound EllipticWeakCutoffSourceBound EllipticPlateauGradientBound
  EllipticCompactTestNorm EllipticWeakRestrictedData EllipticSupportedFieldComparison
  EllipticCutoffWeightedNorm EllipticEnergyEstimates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakBallEstimate.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation Rmet := (real_line_metric R).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.
Variables lambda c M : R.
Variables (Omega : partial_function T TH) (chi : partial_function T TY).
Variable f : X -> Y.
Local Notation Tt := (fun g : X -> Y => partial_function_total (fun x : T => (g x : TY))).
Local Notation Ht := (fun g : X -> H => partial_function_total (fun x : T => (g x : TH))).
Variable b : T.
Variables r rho : R.
Local Notation Br := (metric_open_ball b r).
Local Notation BR := (metric_open_ball b rho).

(** Source for [elliptic_weak_ball_gradient_estimate]: the
    final bound on Federer 5.2.3, pp. 536–537, with the
    class-one tests already available through regularization. *)
Theorem elliptic_weak_ball_gradient_estimate (a p om ch : R) :
  @open NT U -> 0<=c -> c<=M ->
  (forall x, U x -> (symmetric_operator_norm GH.1 NR (A x) <= M%:E)%E) ->
  norm_class GX GY U f 1%N ->
  is_measure_measurable_function nu Omega -> is_measure_measurable_function nu chi ->
  is_elliptic_class_one_weak_equation U A lambda Omega chi f ->
  is_elliptic_class_one_shifted_coercivity U A lambda c ->
  0<r -> r<rho -> BR `<=` S ->
  elliptic_ball_l2_norm b r (Ht (D f)) = a%:E ->
  elliptic_ball_l2_norm b rho (Tt f) = p%:E ->
  elliptic_ball_l2_norm b rho Omega = om%:E ->
  elliptic_ball_l2_norm b rho chi = ch%:E ->
  c * a<=om+(rho-r) * ch+Num.sqrt c * Num.sqrt M * p/(rho-r).
Proof.
move=> hU hc hcM hA hf hOm hChi hWeak hShift hr hGap hBall han hpn hOn hCn.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
pose hR := measure_restrict_is_measure hm BR.
pose hI := measure_restrict_is_measure hm Br.
have hM := le_trans hc hcM.
have hMeasU := @euclidean_distribution_measure_open R m U hU.
have hMeB t : measure_measurable mu (metric_open_ball b t).
  exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
    (@metric_open_ball_open R T b t)).
have hMeRB := measure_restrict_measurable S (hMeB rho).
have hSmallU : Br `<=` S by move=> x hx; exact: @hBall x (lt_trans hx hGap).
have hCont := norm_class_continuous hf.
have hGrad := elliptic_gradient_hilbert_continuous hf.
have hF := @elliptic_restricted_continuous_field_measurable R m Y J hY U S f
  (fun _ hx=>hx) hCont.
have hFB := @elliptic_restricted_continuous_field_measurable R m Y J hY U BR f hBall hCont.
have hDFB := @elliptic_restricted_continuous_field_measurable R m H Q hH U Br (D f) hSmallU hGrad.
have hNormB (V : lmodType R) (P : V -> V -> R) (hP : is_inner_product P)
    (F : partial_function T (inner_metric_space hP)) :
    elliptic_l2_norm (measure_restrict nu BR) F = elliptic_ball_l2_norm b rho F.
  exact: (@elliptic_l2_nested_restriction R T V P hP mu F S BR hBall).
have hOF := @measurable_function_for_restricted_measure R T TH nu hn BR Omega hOm.
have hCF := @measurable_function_for_restricted_measure R T TY nu hn BR chi hChi.
have hP0 : 0<=p.
  have h := elliptic_l2_norm_nonnegative hR hFB.
  by rewrite /elliptic_ball_l2_norm in hpn; rewrite hpn lee_fin in h.
have hA0 : 0<=a.
  have h := elliptic_l2_norm_nonnegative hI hDFB.
  by rewrite /elliptic_ball_l2_norm in han; rewrite han lee_fin in h.
have hOm0 : 0<=om.
  have h := elliptic_l2_norm_nonnegative (measure_restrict_is_measure hn BR) hOF.
  by rewrite hNormB hOn lee_fin in h.
have hCh0 : 0<=ch.
  have h := elliptic_l2_norm_nonnegative (measure_restrict_is_measure hn BR) hCF.
  by rewrite hNormB hCn lee_fin in h.
have hOuter := elliptic_total_l2_squared_integral hR hFB.
rewrite /elliptic_ball_l2_norm in hpn.
rewrite hpn /extended_positive_power (real_power_natural_exponent 2%N hP0) in hOuter.
have hOuterSub := (@restricted_integral_zero_extension_iff R T mu hm BR _ _ (hMeB rho)).1 hOuter.
have hInner := elliptic_total_l2_squared_integral hI hDFB.
rewrite /elliptic_ball_l2_norm in han.
rewrite han /extended_positive_power (real_power_natural_exponent 2%N hA0) in hInner.
have hInnerSub := (@restricted_integral_zero_extension_iff R T mu hm Br _ _ (hMeB r)).1 hInner.
have hDist t : metric_open_ball b t = [set x : T | NX (x-b)<t].
  apply: funext=> x; apply: propext.
  change ((mdist b x<t) <-> (NX (x-b)<t)).
  by rewrite inner_metric_distanceE -opprB inner_normN.
have [ell [basis hBasis]] := @hom_space_finite_basis R X Y m
  (@coordinate_basis R m) (@coordinate_basisP R m) k
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hGap0 : 0<rho-r by rewrite subr_gt0.
have hAE : measure_almost_everywhere nu S :=
  @measure_restrict_outside_null R T mu hm S (~` S) (fun x hx=>hx).
(* The cutoff construction on p. 536 requires 0<t<rho-r.
   The final estimate takes t to rho-r from below. *)
have hCut t : 0<t -> t<rho-r -> c * a<=om+t * ch+(Num.sqrt c * Num.sqrt M * p)/t.
  move=> ht htr.
  have [phi [L [hPhi [hPhiRange [hPhiOne [hPhiC [hPhiR [hL [hL' hSlope]]]]]]]]] :=
    @elliptic_radius_cutoff_exists R m b r rho t hr ht htr.
  pose K := @real_function_support R NT phi.
  have hKR : K `<=` BR by rewrite hDist.
  have hKU := subset_trans hKR hBall.
  pose l := t^-1.
  have hl : 0<l by rewrite /l invr_gt0.
  have hSBound x (P : Hom X R^o) (hP : has_norm_differential NX NR setT phi x P) v :
      `|P v|<=l * NX v.
    exact: le_trans (hSlope x P hP v)
      (ler_wpM2r (inner_norm_nonnegative hX v) (ltW hL')).
  have [C [P [hCK [hFClass [hGClass [hOff [hPBound hD]]]]]]] :=
    @elliptic_weak_cutoff_tests R m k U f phi l hf hPhi hPhiC hKU (ltW hl) hSBound.
  pose F (x : X) := phi x*:f x.
  pose G (x : X) := phi x^+2*:f x.
  have hFOff x : ~ smooth_compact_carrier C x -> F x=0.
    rewrite hCK; by move=> hx; exact: (hOff x hx).1.
  have hGOff x : ~ smooth_compact_carrier C x -> G x=0.
    rewrite hCK; by move=> hx; exact: (hOff x hx).2.1.
  have hPOff x : ~ BR x -> P x=0.
    move=> hx; exact: (hOff x (fun h=>hx (@hKR x h))).2.2.
  have [bF [aF [s [hBF [hAF [hGradF hCoer]]]]]] := hShift F C hFClass hFOff.
  have [bG [aG [u [v [hBG [hAG [hPairU [hPairV hWeakEq]]]]]]]] := hWeak G C hGClass hGOff.
  have [q [hQ hCoercive]] := @elliptic_weak_cutoff_energy R m k U A lambda c Omega chi f phi P
    bF aF s bG aG u v hBF hAF hGradF hCoer hBG hAG hPairU hPairV hWeakEq hD.
  have hQupper := @elliptic_weak_cutoff_error_bound R m k U A M f P BR l p q hBall hM (ltW hl)
    hA (fun x _=>hPBound x) hPOff hOuterSub hQ.
  have hDFCont := elliptic_gradient_hilbert_continuous hFClass.
  have hDFOff (x : X) (hx : U x) (hKx : ~ smooth_compact_carrier C x) : D F x=0 :=
    @elliptic_class_one_test_gradient_zero R m k U C F hFClass hFOff x hx hKx.
  have [hDFM [w [hw [hw0 _]]]] := @elliptic_compact_test_l2_finite R m H Q hH U C (D F) hDFCont hDFOff.
  have hWs := elliptic_total_l2_squared_integral hn hDFM.
  rewrite hw /extended_positive_power (real_power_natural_exponent 2%N hw0) in hWs.
  have hWs1 := (@restricted_integral_zero_extension_iff R T mu hm S _ _ hMeasU).1 hWs.
  have hwSq : w^+2 = s := EFin_inj (measure_integral_unique hWs1 hGradF).
  have hBr : [set x : T | NX (x-b)<r] `<=` S by rewrite -hDist.
  have hP1 x : NX (x-b)<r -> phi x = 1 by move=> hx; exact: hPhiOne x (ltW hx).
  rewrite hDist in hInnerSub.
  have hCompare := @elliptic_plateau_gradient_square_bound R m k U f phi b r (a^+2) s
    hf hBr hP1 hInnerSub hGradF.
  have hLe : a<=w by rewrite -(ler_sqr hA0 hw0) hwSq.
  have hPhiU0 := norm_class_continuous (hPhi 0%N).
  have hPhiU : norm_class_zero NX NR U phi.
    move=> x hx; split; first exact: (@hCont x hx).1.
    move=> e he; have [δ [hδ hNear]] := (@hPhiU0 x Logic.I).2 e he.
    exists δ; split=> // z _; exact: hNear z Logic.I.
  have hPCont : norm_class_zero NX NH U P.
    have h0 := norm_class_zero_subtract GH hDFCont
      (@norm_class_zero_scalar_product R X H NX NH GH U phi (D f) hPhiU hGrad).
    apply: (@norm_class_zero_domain_agreement R X H NX NH U
      (fun x=>D F x-phi x*:D f x) P _ h0).
    move=> x hx; by rewrite (hD x hx).1 addrK.
  have hPM := @elliptic_restricted_continuous_field_measurable R m H Q hH U S P
    (fun _ hx=>hx) hPCont.
  have hFM := @elliptic_restricted_continuous_field_measurable R m Y J hY U S F
    (fun _ hx=>hx) (norm_class_continuous hFClass).
  have hf0 : elliptic_l2_norm (measure_restrict nu BR) (Tt f) = p%:E by rewrite hNormB.
  have hPCmp : measure_almost_everywhere nu [set x | exists u v,
    partial_function_graph (Ht P) x u /\ partial_function_graph (Tt f) x v /\
    ((BR x -> NH u<=l*NY v) /\ (~BR x -> u=0))].
    apply: (measure_almost_everywhere_mono hn _ hAE)=> x _.
    exists (P x),(f x); split; first by [].
    split; first by [].
    split; [exact: (fun _=>hPBound x)|exact: hPOff x].
  have [pP [hpP [hpP0 hpPLe]]] := @elliptic_supported_field_comparison R T H Y Q J hH hY
    nu hn BR (Ht P) (Tt f) l p hl hMeRB hPM hF hf0 hPCmp.
  have hFCmp : measure_almost_everywhere nu [set x | exists u v,
    partial_function_graph (Tt F) x u /\ partial_function_graph (Tt f) x v /\
    ((BR x -> NY u<=1*NY v) /\ (~BR x -> u=0))].
    apply: (measure_almost_everywhere_mono hn _ hAE)=> x _.
    exists (F x),(f x); split; first by [].
    split; first by [].
    split.
    - move=> _; rewrite /F inner_normZ.
      have hAmp : `|phi x|<=1.
        by rewrite (ger0_norm (andP (hPhiRange x)).1); exact: (andP (hPhiRange x)).2.
      exact (ler_wpM2r (inner_norm_nonnegative hY (f x)) hAmp).
    - move=> hxR; apply: hFOff=> hKx.
      apply: hxR; apply: (@hKR x).
      by move: hKx; rewrite hCK.
  have [pF [hpF [hpF0 hpFLe]]] := @elliptic_supported_field_comparison R T Y Y J J hY hY
    nu hn BR (Tt F) (Tt f) 1 p ltr01 hMeRB hFM hF hf0 hFCmp.
  have hPhiCont : continuous (fun x : T => (phi x : Rmet)).
    move=> x.
    pose RT := real_norm_metric_space GR.
    have hPhiN := @continuous_comp [the topologicalType of NT] [the topologicalType of RT]
      [the topologicalType of Rmet] (fun y : NT => (phi y : RT)) (fun y : RT => (y : Rmet)) x
      (@norm_class_zero_continuous_at R X R^o NX NR GX GR setT phi x hPhiU0 Logic.I)
      (@scalar_norm_real_identity_continuous R (phi x)).
    exact (@continuous_comp [the topologicalType of T] [the topologicalType of NT]
      [the topologicalType of Rmet] (fun y : T => (y : NT)) (fun y : NT => (phi y : Rmet)) x
      (@euclidean_distribution_inner_to_norm R m x) hPhiN).
  have hPhiMeas : is_measure_measurable_function nu (partial_function_total (fun x : T => (phi x : Rmet))).
    constructor.
    - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hn.
    - move=> W hW; rewrite partial_function_total_preimage.
      apply: measure_restrict_measurable.
      exact (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
        ((continuousP (fun x : T => (phi x : Rmet))).1 hPhiCont W hW)).
  have hAmp x : `|phi x|<=1.
    by rewrite (ger0_norm (andP (hPhiRange x)).1); exact: (andP (hPhiRange x)).2.
  have hPhiOff (x : T) : ~BR x -> phi x=0.
    move=> hx; exact: (@real_function_zero_off_support R NT phi x (fun h=>hx (@hKR x h))).
  have hOmegaR : elliptic_l2_norm (measure_restrict nu BR) Omega = om%:E by rewrite hNormB.
  have hChiR : elliptic_l2_norm (measure_restrict nu BR) chi = ch%:E by rewrite hNormB.
  have hOmegaW := @elliptic_weighted_field_measurable R T H Q hH ell basis hBasis
    nu hn phi hPhiMeas Omega hOm.
  have hChiW := @elliptic_weighted_field_measurable R T Y J hY k
    (@coordinate_basis R k) (@coordinate_basisP R k) nu hn phi hPhiMeas chi hChi.
  have [o [ho [ho0 hoLe]]] := @elliptic_cutoff_weighted_l2_bound R T H Q hH ell basis hBasis
    nu hn phi hPhiMeas Omega hOm BR 1 om hMeRB ltr01 hAmp hPhiOff hOmegaR.
  have [z [hz [hz0 hzLe]]] := @elliptic_cutoff_weighted_l2_bound R T Y J hY k
    (@coordinate_basis R k) (@coordinate_basisP R k) nu hn phi hPhiMeas chi hChi
    BR 1 ch hMeRB ltr01 hAmp hPhiOff hChiR.
  have hUV := @elliptic_weak_cutoff_source_bound R m k U Omega chi f phi P pP w pF o z u v
    hOm hChi hOmegaW ho hChiW hz hPM hpP hDFM hw hFM hpF hD hPairU hPairV.
  rewrite !mul1r in hpFLe hoLe hzLe.
  have hUV0 := ler_pM ho0 hpP0 hoLe hpPLe.
  have hUV1 := ler_wpM2r hw0 hoLe.
  have hUV2 := ler_pM hz0 hpF0 hzLe hpFLe.
  have hUV' := le_trans hUV (lerD (lerD hUV0 hUV1) hUV2).
  have hQ0 : exists q0, is_elliptic_energy U A P P q0 /\ q0<=M * (l * p)^+2 /\ c * w^+2<=q0+(u+v).
    exists q; split=> //; split=> //.
    by rewrite hwSq addrA.
  have hLocal := @elliptic_weak_cutoff_gradient_bound R m k U A c M P
    l p a om ch w (u+v) hc hcM hl hP0 hA0 hOm0 hCh0 hw0 hLe hQ0 hUV'.
  have hScale : om+ch/l+Num.sqrt c * Num.sqrt M * (l * p) =
      om+t * ch+(Num.sqrt c * Num.sqrt M * p)/t by rewrite /l invrK; ring.
  by rewrite hScale in hLocal.
exact: (@elliptic_weak_radius_limit R (rho-r) (c * a) om ch (Num.sqrt c * Num.sqrt M * p)
  hGap0 hCh0 (mulr_ge0 (mulr_ge0 (sqrtr_ge0 _) (sqrtr_ge0 _)) hP0) hCut).
Qed.
End WeakBallEstimate.
