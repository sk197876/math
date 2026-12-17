(** Federer (1969), 4.3.4, p. 441. For a normal current and
    any Lipschitz scalar function gamma, contraction with
    f^# D gamma equals the signed boundary difference. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityLinearMaps NormOpenDomainLaws NormCompactFunctionBound NormBoundedLinearTopology
  NormClassZeroTopology OpenLocalLipschitzCompact InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanScalarCoordinateMaps
  FiniteCoordinates AlternatingZero CurrentDomain CurrentSpaces CurrentDegreeTransport
  CurrentBoundary CurrentBoundarySupport CurrentEvaluation CurrentCoefficientNorms
  CurrentIntegrationCriterion NormalCurrentsUP SmoothCompactSet NormalisedCurrentSealed
  FlatCurrentFinite
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMeasurableMultiplierUP CurrentMeasurableProducts CurrentSliceFlatError
  CurrentRadonSupport CurrentLipschitzCompactPlateau EuclideanLocalLipschitzCompactSupport
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition MetricLipschitzComposition
  CurrentApproximationOpenRestriction NormMetricScaleContinuity EuclideanOneNormDifferential
  MapSliceCurrent MapSliceSmoothLimit SlicePropertiesIntegral MeasureUP MeasureAlmostUP
  AlternatingPairing ScalarCoefficients AlternatingProduct
  MeasureAlmostBasic MeasureIntegralUniqueness SliceScalarDerivativeField
  SliceScalarTrapezoidMap SliceScalarTrapezoidBoundary SliceScalarBallTrapezoid
  SliceScalarTheorem SliceScalarLipschitzIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarLipschitzBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation p := (@euclidean_one_project R).
Local Notation pc := (@euclidean_scalar_coordinate_map R 1 ord0).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation Spt d := (@current_support R h2 n U hU d).
Local Notation TrC a b H := (@current_degree_transport R h2 n U hU a b H).
Local Notation bd d := (@current_boundary R h2 n d U hU).
Local Notation Rep d := (@is_integration_representable_current R h2 n d U hU).
Local Notation mu d S hS := (@NormalisedCurrent.measure R h2 n d U hU S hS).
Local Notation W0 w := (fun x : UT => @zero_form R X R^o (w x)).
Local Notation LS d S hS w := (is_locally_summable_current_field
  (@current_form_comass_real_norm R h2 n 0%N) (mu d S hS) (W0 w)).
Local Notation Cut d S hS w hw := (@current_measurable_contraction R h2 n 0%N d U hU S hS (W0 w) hw).
Local Notation GLocal f hf := (@metric_local_lipschitz_domain_restriction R XT YT Full U
  f (fun _ _ => Logic.I) (metric_lipschitz_is_local hf)).

(** Source for [slice_scalar_coefficient_support_agreement]: the
    scalar contraction in Federer 4.3.4, p. 441, only samples the
    support, by 4.1.1, p. 345, and 4.1.7, pp. 355–356. *)
Local Lemma slice_scalar_coefficient_support_agreement d (S : C d) (hS : Rep d S)
    (u v : UT -> R) (hu : LS d S hS u) (hv : LS d S hS v) :
  (forall x : UT, Spt d S (set_val x) -> u x = v x) -> Cut d S hS u hu = Cut d S hS v hv.
Proof.
move=> hUV; apply: current_values_extensional=> psi.
have hL := @current_measurable_contraction_action R h2 n 0%N d U hU S hS (W0 u) hu psi.
have hR := @current_measurable_contraction_action R h2 n 0%N d U hU S hS (W0 v) hv psi.
have hBase := normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n d U hU S hS).
have hm := distribution_representation_measure hBase.
have hSupport := @current_radon_outside_support_null R h2 n d U hU S hS.
pose E w (x : UT) := pairing (@NormalisedCurrent.auxiliary_density R h2 n d U hU S hS x)
  (form_wedge h2 (scalar_bilinear R) (W0 w x)
    (@current_test_value R h2 n U hU d psi (set_val x))).
have hEqual : measure_almost_everywhere (mu d S hS) [set x | E u x = E v x].
  apply: (measure_almost_everywhere_mono hm _ hSupport)=> x hx.
  by change (E u x = E v x); rewrite /E (hUV x hx).
have h := slice_real_total_almost_integral hm hEqual hL.
have hE := measure_integral_unique h hR.
exact: EFin_inj hE.
Qed.

Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable G : Y -> Y.
Hypothesis hG : @is_metric_lipschitz R YT YT setT G.
Local Notation w := (fun x : UT => p (G (f (set_val x)))).

Local Lemma slice_scalar_lipschitz_composed_summable d (S : C d) (hS : Rep d S) : LS d S hS w.
Proof.
have hComp := @metric_local_lipschitz_composition R XT YT YT U setT
  f G (fun _ _ => Logic.I) hf (metric_lipschitz_is_local hG).
have hClass := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  U (fun x => G (f x)) hU hComp.
have hCont := @norm_class_zero_restriction_continuous R X Y NX NY hNX hNY U
  (fun x => G (f x)) hClass.
have hP : continuous (fun y : YT => (p y : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R YT (real_line_metric R) _ 1 ler01).
  by move=> y z; rewrite real_line_metric_distanceE -slice_scalar_line_distance
    real_norm_metric_distanceE mul1r.
have hBase := normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n d U hU S hS).
apply: (@current_slice_continuous_zero_form_locally_summable R h2 n U _
  (distribution_representation_measure hBase) (distribution_representation_radon hBase)).
move=> x; exact: continuous_comp (hCont x) (hP (G (f (set_val x)))).
Qed.

Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.
Local Notation TS := (TrC _ _ (esym (addn1 m)) T).
Local Notation K := (@slice_scalar_support_index R h2 n m U hU T hN).
Local Notation hTK := (fun (x : X) (hx : Spt m.+1 T x) => hx).
Local Notation hFlat := (@slice_scalar_original_flat R h2 n m U hU T hN K hTK).

(** Source for [federer_4_3_4_lipschitz_boundary]: the
    opening formula of Federer 4.3.4, p. 441,
    T restricted f^#D gamma = (boundary T) restricted (gamma
    composed with f) minus boundary(T restricted (gamma composed
    with f)). The Baire representative is the derivative wherever
    defined, and its values elsewhere have no effect by 4.3.1. *)
Theorem federer_4_3_4_lipschitz_boundary :
  exists Phi : Y -> R, @is_slice_bounded_baire_function R 1 Phi /\
  (forall y (D : Hom Y Y), has_norm_differential NY NY setT G y D ->
    forall v, D v = Phi y *: v) /\
  @map_slice_form_contraction R h2 n 1 m U hU f hf TS hFlat
    (@slice_scalar_volume_form R h2 1 Phi) =
  @current_slice_radial_Q R h2 n m U hU T hN.1.1 hN.1.2 w
    (@slice_scalar_lipschitz_composed_summable m (bd m T) hN.1.2)
    (@slice_scalar_lipschitz_composed_summable m.+1 T hN.1.1).
Proof.
have [Phi [hPhi hdPhi]] := @slice_scalar_derivative_field_exists R G hG.
exists Phi; split=> //; split=> //.
have [F [W [D hData]]] :=
  @current_lipschitz_compact_plateau_exists R X Y NX NY hNX hNY n
    (@coordinate_basis R n) (@coordinate_basisP R n) U hU K f hf.
have [hW [hKW [hWU [hEq [hD [_ [hOff hLocal]]]]]]] := hData.
have [L [hL hLF]] := @euclidean_local_lipschitz_compact_support_global R n Y NY hNY
  F D hD hOff hLocal.
have hF : @is_metric_lipschitz R XT YT Full F.
  apply: (@metric_lipschitz_of_bound R XT YT Full F L).
  split; first exact: ltW hL.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE; exact: hLF.
have hF0 := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY Full F hFull hLocal.
have [M [hM hFM]] := @norm_class_zero_compact_bounded R X Y NX NY hNX hNY Full D F
  hD (subsetT D) hF0.
have hFBound x : NY (F x) <= M.
  case: (pselect (D x))=> hx; first exact: hFM x hx.
  by rewrite (hOff x hx) (real_seminorm_zero hNY.1); exact: ltW hM.
have [A [hA hGL]] := hG.
pose B := A*M + NY (G 0).
have hRange x : -B <= p (G (F x)) <= B.
  have hDist := hGL.2 (F x) 0 Logic.I Logic.I.
  rewrite !real_norm_metric_distanceE subr0 in hDist.
  have hTriangle := real_seminorm_triangle hNY.1 (G (F x)-G 0) (G 0).
  rewrite subrK in hTriangle.
  have h := le_trans hTriangle (lerD (le_trans hDist (ler_wpM2l (ltW hA) (hFBound x))) (lexx _)).
  by rewrite euclidean_one_norm_coordinate ler_norml in h; exact: h.
pose hFU := GLocal F hF.
have hWI x : W x -> norm_domain_interior NX W x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: open_nbhs_nbhs (conj hW hx).
have hSptS : Spt (m+1)%N TS `<=` W.
  move=> x hx; apply: hKW.
  have hK := @supported_normal_current_is_flat R h2 n m.+1 U hU K T (conj hN hTK).
  exact: (@flat_current_supported_support R h2 n (m+1)%N U hU K TS
    (@slice_scalar_flat_index_transport R h2 n U hU K m.+1 (m+1)%N (esym (addn1 m)) T hK) x hx).
have hGerm := @map_slice_form_contraction_locality R h2 n 0 m U hU W hWI hWU
  f F hf hFU (fun x hx => esym (hEq x hx)) TS hFlat hSptS
  (@slice_scalar_volume_form R h2 1 Phi) (slice_scalar_volume_form_baire h2 hPhi).
have hIdentity := @slice_scalar_lipschitz_bounded_source_identity R h2 n m U hU
  T hN K hTK F hF G hG (-B) B hRange Phi hPhi hdPhi.
rewrite hGerm hIdentity /current_slice_radial_Q.
have hBD := @current_boundary_support_subset R h2 n m U hU T.
have hAgree d (S : C d) (hS : Rep d S) :
  Spt d S `<=` Spt m.+1 T -> forall x : UT, Spt d S (set_val x) ->
    p (G (F (set_val x))) = w x.
  move=> hSpt x hx; by rewrite /w (hEq _ (hKW _ (hSpt _ hx))).
rewrite (@slice_scalar_coefficient_support_agreement m (bd m T) hN.1.2 _ _ _
  (@slice_scalar_lipschitz_composed_summable m (bd m T) hN.1.2) (hAgree m (bd m T) hN.1.2 hBD)).
by rewrite (@slice_scalar_coefficient_support_agreement m.+1 T hN.1.1 _ _ _
  (@slice_scalar_lipschitz_composed_summable m.+1 T hN.1.1)
  (hAgree m.+1 T hN.1.1 (fun _ hx => hx))).
Qed.
End SliceScalarLipschitzBoundary.
