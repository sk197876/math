(** Federer (1969), 4.3.4, p. 441: pass the smooth boundary pairing
    to a Lipschitz scalar coefficient. Smooth approximations are
    used in the original compact current image of 4.1.14. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP NormMetric
  NormMetricScaleContinuity NormSequenceLimitUnique NormDifferentialUP
  NormDifferential InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanScalarCoordinateMaps
  NormRegularity NormRegularityOperations NormRegularityLinearMaps NormOpenDomainLaws
  EuclideanHomOperator LipschitzUP LipschitzBasic AlternatingForms AlternatingZero AlternatingDual
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentZeroCovectorMaps
  CurrentIntegrationCriterion
  CurrentBoundary CurrentBoundarySupport CurrentContraction CurrentEvaluation CurrentDegreeTransport
  CurrentTestFormProduct CurrentScalarCutoffFormTest CurrentScalarCutoffs
  NormalCurrentBoundary NormalCurrentsUP NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMeasurableMultiplierUP CurrentMeasurableProducts CurrentPushforwardDirac
  CurrentSliceCutoff CurrentSlicesUP CurrentSliceFlatError CurrentSliceCoefficientConvergence
  CurrentLipschitzLebesgueActionFamilyUP CurrentLipschitzLebesgueActionFamilySealed
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzImageOriginalApproximation
  CurrentLipschitzCompactImage
  CurrentMapDifferential CurrentMapDifferentialOpenRestriction
  CurrentCompactPushforwardAlgebra CurrentSmoothApproximationUP
  CurrentApproximationOpenRestriction
  CurrentPushforwardSealed CurrentPushforwardUP DifferentialFormPullbackUP
  SmoothFormPullbackSealed SmoothFormPullbackUP CurrentTestNearSupportAgreement
  SmoothCompactSet SmoothTestSpaces FlatCurrentsUP FlatCurrentBoundary FlatCurrentFinite
  FlatCurrentSmoothContraction CurrentWeakSequenceLimit
  SliceScalarTrapezoidMap SliceScalarBoundarySign.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarTrapezoidBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation p := (@euclidean_one_project R).
Local Notation cp := (@euclidean_scalar_coordinate_map R 1 ord0).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation CY d := (@current_space R h2 1 Full hFull d).
Local Notation E d := (@current_smooth_space R h2 n U hU d).
Local Notation DT d := (@current_test_space R h2 n U hU d).
Local Notation DY d := (@current_test_space R h2 1 Full hFull d).
Local Notation hE d := (@current_smooth_space_laws R h2 n U hU d).
Local Notation hEY d := (@current_smooth_space_laws R h2 1 Full hFull d).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation tv d := (@current_test_value R h2 n U hU d).
Local Notation ev d := (@current_smooth_value R h2 n U hU d).
Local Notation tvY d := (@current_test_value R h2 1 Full hFull d).
Local Notation val d := (@current_value R h2 n U hU d).
Local Notation valY d := (@current_value R h2 1 Full hFull d).
Local Notation bd d := (@current_boundary R h2 n d U hU).
Local Notation TrC a b H := (@current_degree_transport R h2 n U hU a b H).
Local Notation P a b := (@current_contraction R h2 n a b U hU).
Local Notation P0 d := (@current_form_comass R h2 n d).
Local Notation hP0 d := (@current_form_comass_real_norm R h2 n d).
Local Notation FlatK d K := (@is_flat_current_supported_in R h2 n d U hU K).
Local Notation rep d P hP :=
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n d U hU P hP)).

(** Source for [slice_scalar_flat_index_transport]: the equal-degree
    identification used by the one-dimensional notation of 4.3.4,
    p. 440, preserves membership in the original fixed flat space. *)
Lemma slice_scalar_flat_index_transport K d j (H : d=j) (T : C d) :
  FlatK d K T -> FlatK j K (TrC _ _ H T).
Proof. by case: j / H. Qed.

(** Source for [slice_scalar_smooth_contraction_near_support]: the
    compact test approximation of 4.3.4, p. 441, may use cutoffs equal
    to one near the original support, by 4.1.7, p. 359. *)
Local Lemma slice_scalar_smooth_contraction_near_support d (P1 : C d)
    (b c : E 0%N) (W : set X) :
  @open XT W -> W `<=` U ->
  @current_support R h2 n U hU d P1 `<=` W ->
  (forall x, W x -> ev 0%N b x = ev 0%N c x) ->
  P 0 d b P1 = P 0 d c P1.
Proof.
move=> hW hWU hW1 hBC; apply: current_values_extensional=> phi.
rewrite (@current_contraction_evaluation R h2 n 0%N d U hU b P1 phi)
  (@current_contraction_evaluation R h2 n 0%N d U hU c P1 phi).
apply: (@current_test_near_support_values_equal R h2 n (0+d)%N U hU P1
  (@current_test_form_product R h2 n 0%N d U hU b phi)
  (@current_test_form_product R h2 n 0%N d U hU c phi) W hW hW1)=> x hx.
by rewrite (@current_test_form_product_values R h2 n 0%N d U hU b phi x (hWU x hx))
  (@current_test_form_product_values R h2 n 0%N d U hU c phi x (hWU x hx)) (hBC x hx).
Qed.

Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.
Variable psi : DT m.
Variable K : smooth_compact_set hNX U.
Hypothesis hTK : @current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.
Local Notation TS := (TrC _ _ (esym (addn1 m)) T).
Local Notation S := (P m 1 (inc m psi) TS).
Local Notation hT := hN.1.1.
Local Notation hBT := hN.1.2.
Local Notation zr := (@current_scalar_zero_form R n).

(** Source for [slice_scalar_test_contraction_index]: the contraction
    against a test in 4.3.1, p. 435, lies in the same compact-index flat
    space after subtracting the test degree, by 4.1.17, p. 374. *)
Lemma slice_scalar_test_contraction_index : FlatK 1%N K S.
Proof.
have hF := @supported_normal_current_is_flat R h2 n m.+1 U hU K T (conj hN hTK).
have hTS := @slice_scalar_flat_index_transport K m.+1 (m+1)%N (esym (addn1 m)) T hF.
exact: (@flat_current_smooth_contraction_supported R h2 n m 1 U hU K
  (inc m psi) TS hTS).
Qed.

Variable F : X -> Y.
Hypothesis hLip : @is_metric_lipschitz R XT YT setT F.
Local Notation v := (fun x : X => p (F x)).
Local Notation w := (fun x : UT => v (set_val x)).

(** Source for [slice_scalar_lipschitz_coefficient_summable]: the
    Lipschitz coefficient of the scalar boundary identity of 4.3.4,
    p. 441, is locally summable for each original Radon variation. *)
Lemma slice_scalar_lipschitz_coefficient_summable d (P1 : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P1) :
  is_locally_summable_current_field (hP0 0%N)
    (@NormalisedCurrent.measure R h2 n d U hU P1 hP)
    (fun x : UT => @zero_form R X R^o (w x)).
Proof.
have [L hL] := hLip.
have hv : continuous (v : XT -> real_line_metric R).
  apply: (@metric_fixed_lipschitz_continuous R XT (real_line_metric R) v L hL.2.1).
  by move=> x y; rewrite real_line_metric_distanceE -slice_scalar_line_distance;
    exact: hL.2.2 x y Logic.I Logic.I.
apply: current_slice_continuous_zero_form_locally_summable.
- exact: distribution_representation_measure (rep d P1 hP).
- exact: distribution_representation_radon (rep d P1 hP).
- exact: (@current_slice_composed_continuous R n U v hv).
Qed.

Local Notation hQ := (@current_slice_radial_Q R h2 n m U hU T hT hBT w
  (@slice_scalar_lipschitz_coefficient_summable m (bd m T) hBT)
  (@slice_scalar_lipschitz_coefficient_summable m.+1 T hT)).
Local Notation hLocal := (@metric_local_lipschitz_domain_restriction R XT YT setT U
  F (fun _ _ => Logic.I) (metric_lipschitz_is_local hLip)).
Local Notation hFlatBS := (ex_intro (fun K0 => FlatK 0%N K0 (bd 0%N S)) K
  (@flat_current_boundary_supported R h2 n 0%N U hU K S slice_scalar_test_contraction_index)).

Section ScalarImageInterval.
Variables lower upper : R.
Hypothesis hRange : forall x, (lower <= p (F x) <= upper)%R.
Variable alpha : DY 0%N.
Hypothesis hAlpha : forall y, (lower-1 <= p y <= upper+1)%R ->
  tvY 0%N alpha y = @zero_form R Y R^o (p y).

(** Source for [slice_scalar_boundary_image_interval_action]: the scalar pairing
    after the boundary identity of 4.3.4, p. 441. Smooth approximants
    to the target scalar map converge on compact pushforwards by
    4.1.14, pp. 370–371, and on the two contractions defined in
    4.1.7, pp. 355–356. *)
Theorem slice_scalar_boundary_image_interval_action :
  valY 0%N (@CurrentFlatLipschitzPushforward.value R h2 n 1 0%N U Full hU hFull
    F (fun _ _ => Logic.I) hLocal (bd 0%N S) hFlatBS) alpha =
  (-1:R)^+m * val m hQ psi.
Proof.
pose B := bd 0%N S.
pose hBK := @flat_current_boundary_supported R h2 n 0%N U hU K S
  slice_scalar_test_contraction_index.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 n 1 0%N U Full hU hFull
  F (fun _ _ => Logic.I) hLocal B hFlatBS.
have hQL := (@CurrentFlatLipschitzPushforward.laws R h2 n 1 0%N U Full hU hFull
  F (fun _ _ => Logic.I) hLocal B hFlatBS).2 K hBK.
have [L hL] := hLip.
have hBnd x y : NY (F x-F y) <= L * NX (x-y) :=
  hL.2.2 x y Logic.I Logic.I.
pose g := @CurrentLipschitzLebesgueActionFamily.value R n 1 F L hL.2.1 hBnd.
have hFamily := @CurrentLipschitzLebesgueActionFamily.laws R n 1 F L hL.2.1 hBnd.
have hSmooth i := current_lipschitz_lebesgue_action_family_smooth hFamily i.
have hApp : @is_current_smooth_approximation R n 1 U Full K F g.
  constructor.
  - by [].
  - move=> i j; exact: (@norm_class_open_restriction R X Y NX NY hNX hNY setT U
      (g i) j (fun _ _ => Logic.I) hU (hSmooth i j)).
  - exists L; split; first exact: hL.2.1.
    move=> i x hx.
    rewrite (@current_map_differential_open_restriction R n 1 U setT hU
      (fun _ _ => Logic.I) (g i) (hSmooth i) x (smooth_compact_in_domain K x hx)).
    exact: (@current_lipschitz_lebesgue_action_family_differential_bound
      R n 1 F L g hFamily i x).
  - move=> eps he.
    have [N hN1] := current_lipschitz_lebesgue_action_family_uniform hFamily he.
    by exists N=> i hi x _; exact: hN1 i hi x.
pose hCompact := @flat_supported_current_compact R h2 n 0%N U hU K B hBK.
pose Pi i := @current_compact_map_pushforward R h2 n 1 U Full hU hFull
  (g i) (current_smooth_approximation_image hApp i)
  (current_smooth_approximation_class hApp i) 0%N B hCompact.
have hWeakPush := @current_lipschitz_image_original_approximation_weak R h2 n 1 0%N
  U Full hU hFull F (fun _ _ => Logic.I) hLocal K B hBK Q hQL g hApp.
have hExists i : exists beta : E 0%N,
    forall x, U x -> ev 0%N beta x = zr (p (g i x)).
  apply: (@current_slice_smooth_scalar_realisation R h2 n U hU
    (fun x => p (g i x)))=> j.
  exact: (@norm_class_postcompose_linear R X Y R^o NX NY (fun a : R^o => `|a|)
    hNX hNY (@scalar_absolute_value_norm R) U (g i) cp j
    (@euclidean_scalar_coordinate_bounded R 1 ord0)
    (current_smooth_approximation_class hApp i j)).
have [beta hBeta] := choice hExists.
have hUniform (eps : R) : 0 < eps -> exists N, forall i, (N<=i)%N ->
    forall x : UT, P0 0%N (zr (w x) - ev 0%N (beta i) (set_val x)) < eps.
  move=> he.
  have [N hN1] := current_lipschitz_lebesgue_action_family_uniform hFamily he.
  exists N=> i hi x.
  rewrite (hBeta i _ (set_valP x)) current_zero_form_coefficient_norm.
  pose coef := @current_zero_form_coefficient R n.
  have hScalar : coef (zr (w x) - zr (p (g i (set_val x)))) =
      w x - p (g i (set_val x)).
    rewrite (linB (hom_linear coef)).
    exact: (congr2 (fun a b : R => a-b) (@current_scalar_zero_form_inverse R n (w x))
      (@current_scalar_zero_form_inverse R n (p (g i (set_val x))))).
  change (`|coef (zr (w x) - zr (p (g i (set_val x))))| < eps).
  have hNearX := hN1 i hi (set_val x).
  rewrite (@slice_scalar_line_distance R (g i (set_val x)) (F (set_val x))) in hNearX.
  by rewrite hScalar distrC; exact: hNearX.
pose hBoundaryNormal := @normal_current_boundary R h2 n U hU m T hN.
have hWeakProduct := @current_normal_zero_form_boundary_difference_weak_limit R h2 n m
  U hU T hN (fun x => @zero_form R X R^o (w x))
  (@slice_scalar_lipschitz_coefficient_summable m.+1 T hT)
  (@slice_scalar_lipschitz_coefficient_summable m (bd m T) hBoundaryNormal.1.1)
  beta hUniform.
have hProof : hBoundaryNormal.1.1 = hBT := Prop_irrelevance _ _.
rewrite hProof in hWeakProduct.
have [chi [W [hW [hKW [hWU hChi]]]]] :=
  @current_compact_scalar_cutoff R h2 n U hU K.
pose eta i := @current_scalar_cutoff_form_test R h2 n 0%N U hU (beta i) chi.
have hEta i x : W x -> tv 0%N (eta i) x = ev 0%N (beta i) x.
  move=> hx; rewrite /eta (@current_scalar_cutoff_form_test_values R h2 n 0%N U hU
    (beta i) chi x (hWU x hx)).
  by rewrite (hChi x hx) zero_formK scale1r.
have hBW x : @current_support R h2 n U hU 0%N B x -> W x.
  move=> hx; apply: hKW.
  exact: (@flat_current_supported_support R h2 n 0%N U hU K B hBK x hx).
have [N hNear] := current_lipschitz_lebesgue_action_family_uniform hFamily (@ltr01 R).
have hTail i : (N<=i)%N -> valY 0%N (Pi i) alpha = val 0%N B (eta i).
  move=> hi; rewrite /Pi /current_compact_map_pushforward.
  apply: CurrentPushforward.laws.
  exists W; split=> //; split=> //; split=> // x hx.
  rewrite (hEta i x hx) (hBeta i _ (hWU x hx)).
  pose hg := current_smooth_approximation_class hApp i.
  pose image := current_smooth_approximation_image hApp i.
  pose pull := @SmoothFormPullback.operator R h2 n 1 0%N U Full hU hFull (g i) image hg.
  change (zr (p (g i x)) = ev 0%N (pull (smooth_test_inclusion (hEY 0%N) alpha)) x).
  have [D [hD _]] := (@SmoothFormPullback.laws R h2 n 1 0%N U Full hU hFull
    (g i) image hg (smooth_test_inclusion (hEY 0%N) alpha) x (hWU x hx)).2.
  have hVal := @smooth_form_pullback_values R n 1 0%N U Full _ _ _ _ (g i) pull
    (@SmoothFormPullback.laws R h2 n 1 0%N U Full hU hFull (g i) image hg)
    (smooth_test_inclusion (hEY 0%N) alpha) x D (hWU x hx) hD.
  have hG := hNear i hi x.
  rewrite slice_scalar_line_distance in hG.
  have hGmin := le_lt_trans (ler_norm _) hG.
  have hGmax := ler_norm (-(p (g i x)-p (F x))); rewrite normrN in hGmax.
  have hGpos := le_lt_trans hGmax hG.
  have /andP [hVmin hVmax] := hRange x.
  have hgRange : (lower-1 <= p (g i x) <= upper+1)%R by apply/andP; split; lra.
  rewrite hVal.
  change (zr (p (g i x)) =
    A_m_dual (hom_as_linear D) (tvY 0%N alpha (g i x))).
  rewrite (@hAlpha (g i x) hgRange).
  apply: (can_inj (@zero_form_valueK R X R^o)).
  change (zero_form_value (@zero_form R X R^o (p (g i x))) =
    zero_form_value (A_m_dual (hom_as_linear D) (@zero_form R Y R^o (p (g i x))))).
  by rewrite current_pullback_zero_coefficient !zero_formK.
have hSptB x : @current_support R h2 n U hU m (bd m T) x -> W x.
  by move=> hx; apply: hKW; apply: hTK; exact: current_boundary_support_subset hx.
have hEq i : (N<=i)%N -> valY 0%N (Pi i) alpha =
  (-1:R)^+m * val m (P 0 m (beta i) (bd m T) - bd m (P 0 m.+1 (beta i) T)) psi.
  move=> hi; rewrite (hTail i hi).
  rewrite (@slice_scalar_smooth_boundary_sign R h2 n m U hU T psi (eta i)).
  have hCB := @slice_scalar_smooth_contraction_near_support m (bd m T)
    (inc 0%N (eta i)) (beta i) W hW hWU hSptB (hEta i).
  have hCT := @slice_scalar_smooth_contraction_near_support m.+1 T
    (inc 0%N (eta i)) (beta i) W hW hWU (fun x hx=>@hKW x (@hTK x hx)) (hEta i).
  by rewrite hCB hCT.
change (valY 0%N Q alpha = (-1:R)^+m * val m hQ psi).
apply: (@norm_sequence_limit_unique R R^o (fun a:R^o=>`|a|)
  (@scalar_absolute_value_norm R) (fun i=>valY 0%N (Pi i) alpha)).
  exact: hWeakPush alpha.
move=> eps he.
have [M hNearQ] := hWeakProduct psi eps he.
exists (maxn M N)=> i hi.
rewrite (hEq i (leq_trans (leq_maxr _ _) hi)) -mulrBr normrM normrX normrN1 expr1n mul1r.
exact: hNearQ i (leq_trans (leq_maxl _ _) hi).
Qed.
End ScalarImageInterval.

(** Source for [slice_scalar_boundary_image_action]: the specialization
    to the unit-range trapezoid used in Federer 4.3.4, p. 441. *)
Theorem slice_scalar_boundary_image_action
    (hRange : forall x, (0 <= p (F x) <= 1)%R) (alpha : DY 0%N)
    (hAlpha : forall y, (-1 <= p y <= 2)%R ->
      tvY 0%N alpha y = @zero_form R Y R^o (p y)) :
  valY 0%N (@CurrentFlatLipschitzPushforward.value R h2 n 1 0%N U Full hU hFull
    F (fun _ _ => Logic.I) hLocal (bd 0%N S) hFlatBS) alpha =
  (-1:R)^+m * val m hQ psi.
Proof.
apply: (@slice_scalar_boundary_image_interval_action 0 1 hRange alpha).
move=> y; rewrite sub0r.
exact: (@hAlpha y).
Qed.
End SliceScalarTrapezoidBoundary.
