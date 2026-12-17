(** Federer (1969), 4.3.14, p. 453, and 4.3.15, p. 455.
    Exact change of variable for the compact top-degree ball
    actions in the scalar slice quotients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormOpenDomainLaws NormAffineDilationDifferentials
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanLinearMaps CurrentDilation ExteriorGrading
  AlternatingPairing CurrentSpaces CurrentCoefficientNorms CurrentDensityAction
  CompactSummableMultivectors CompactSummableFieldLaws CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CompactSummableAmbientFieldRepresentative
  CompactSummableFullCurrentAction CurrentTopFlatDensity
  CurrentLipschitzLebesgueActionDensity FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  InnerOwnNormTopology MetricClosedBalls LipschitzUP LipschitzBasic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureDensity MeasurePushforward MeasureScaleIntegral MeasureIntegralGraphEquivalence
  PartialZeroExtension NormDifferentialDirectional
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  SummableRealFunctionUP NumericalSum NumericalSumSingleSupport ScaledSubsetIntegralTransport
  CovariantMeasureImage SubsetIntegralAlmostAgreement
  MapSliceBallForm MapSliceTopAction SlicePropertiesDegreeDensity SliceAffineSimilarity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarBallAffine.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Y := (R_n R 1).
Local Notation N := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation YT := (real_norm_metric_space hN).
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation Full := (@setT Y).
Local Notation hFull := (fun (x : Y) (_ : True) => norm_full_domain_interior N x).
Local Notation C := (@current_space R h2 1 Full hFull 1).
Local Notation Flat := (@is_flat_current R h2 1 1 Full hFull).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (euclidean_lebesgue_is_measure R 1).
Local Notation V := (exterior_power Y 1).
Local Notation VN := (@current_vector_mass R h2 1 1).
Local Notation hVN := (@current_vector_mass_real_norm R h2 1 1).
Local Notation Omega := (map_slice_volume_form h2 1).
Local Notation fv := (@compact_summable_field_value R YT V VN hVN Leb hLeb).
Local Notation Ball y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation top Q y r := (@map_slice_top_action R h2 1 Q (map_slice_ball_form h2 y r)).
Variables a : R.
Hypothesis ha : 0 < a.
Variable b : Y.
Local Notation G := (@slice_affine_similarity R 1 a b).
Local Notation hGL := (@slice_affine_similarity_lipschitz R 1 a b ha).
Local Notation hG := (@slice_affine_similarity_local R 1 a b ha).
Local Notation hi := (fun (x : Y) (_ : True) => Logic.I).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 1 1 1 Full Full
  hFull hFull G hi hG).

Local Lemma slice_scalar_ball_affine_preimage y r :
  G @^-1` Ball (G y) (a * r) = Ball y r.
Proof.
apply/seteqP; split=> x.
- change (N (G y - G x) <= a * r -> N (y - x) <= r).
  by rewrite /slice_affine_similarity opprD addrACA subrr addr0 -scalerBr
    (real_seminorm_scale hN.1) (gtr0_norm ha) (ler_pM2l ha).
- change (N (y - x) <= r -> N (G y - G x) <= a * r).
  by rewrite /slice_affine_similarity opprD addrACA subrr addr0 -scalerBr
    (real_seminorm_scale hN.1) (gtr0_norm ha) (ler_pM2l ha).
Qed.

(** Source for [slice_scalar_ball_action_affine]: Federer 4.3.14,
    p. 453, on an arbitrary one-dimensional flat image. The
    degree-one area density has one positive contribution by
    4.1.25–4.1.26, p. 383. The radius and the integral both gain
    the positive factor a by 2.7.16, pp. 134–135, and 2.4.18(1),
    p. 90. The ball-pairing convention is that of 4.3.1, p. 437. *)
Theorem slice_scalar_ball_action_affine (Q : C) (hQ : Flat Q) y r :
  top (Push Q hQ) (G y) (a * r) = a * top Q y r.
Proof.
have [xi hXi] := (@current_top_flat_density R h2 1 Full hFull Q).1 hQ.
have [g [hg _]] := @compact_summable_ambient_field_representative R h2 1 1 xi.
pose raw := @compact_summable_multivector_ambient_value R h2 1 1 Full hFull xi.
have [w [hExt hAct]] := @slice_degree_density_field R h2 1 G hGL xi.
have hActQ : @is_current_density_action R h2 1 1 Leb (fv w) (Push Q hQ).
  have eLocal : @metric_lipschitz_is_local R YT YT Full G hGL = hG := Prop_irrelevance _ _.
  rewrite eLocal in hAct.
  have hEq := @current_flat_lipschitz_pushforward_congruence R h2 1 1 1 Full Full
    hFull hFull G hi hG Q _ hQ
    (@current_lipschitz_lebesgue_action_density_flat R h2 1 1 Full hFull xi) hXi.
  rewrite hEq.
  exact: hAct.
have hDG : @is_current_density_action R h2 1 1 Leb (fv g) Q.
  rewrite hg hXi; exact: compact_summable_full_current_action.
have hGood := @slice_degree_density_fibre R h2 1 G hGL xi (fv w) Omega hExt.
have hLebG : measure_pushforward G Leb = measure_scale a^-1 Leb.
  by have h := @slice_affine_similarity_lebesgue R 1 a b ha; rewrite expr1 in h.
have hF := @norm_affine_dilation_differential R Y N hN a b.
pose P := [set z | exists v : Y -> \bar R,
  (forall x, G x = z -> exists D : Hom Y Y, has_norm_differential N N Full G x D /\
    v x = (Num.sg (@euclidean_det R 1 (hom_as_linear D)) * pairing (raw x) Omega)%:E) /\
  numerical_sum [set x | G x = z] v = Some (pairing (fv w z) Omega)%:E].
have hGood' : measure_almost_everywhere Leb P := hGood.
have hGoodG : measure_almost_everywhere Leb (G @^-1` P).
  rewrite /measure_almost_everywhere.
  have h' : Leb (~` P) = 0 := hGood'.
  change ((measure_pushforward G Leb) (~` P) = 0).
  by rewrite hLebG /measure_scale h' mule0.
have hPair : measure_almost_everywhere Leb [set x | pairing (fv w (G x)) Omega = pairing (fv g x) Omega].
  apply: (measure_almost_everywhere_mono hLeb _ hGoodG)=> x [v [hv hs]].
  have hSing := @numerical_sum_single_support R Y [set z | G z = G x] v x (erefl _).
  have hInjective := can_inj (@slice_affine_similarity_cancel R 1 a b ha).
  have hs' : numerical_sum [set z | G z = G x] v = Some (v x).
    apply: hSing=> z hz.
    have hEq : G z = G x := hz.
    have e : z=x := @hInjective z x hEq.
    by rewrite e eqxx.
  have [D [hD hVal]] := hv x (erefl _).
  have hDer : D = @current_dilation_hom R 1 a := norm_differential_unique hN hN hD (hF x).
  rewrite hs' in hs; case: hs=> hValue.
  change (pairing (fv w (G x)) Omega = pairing (fv g x) Omega).
  apply: EFin_inj.
  by rewrite -hValue hVal hDer slice_affine_similarity_line_det (gtr0_sg ha) mul1r hg.
have hIW := @map_slice_ball_subset_integral R h2 1 (Push Q hQ) w (G y) (a * r) hActQ.
have hIG := @map_slice_ball_subset_integral R h2 1 Q g y r hDG.
have hInv : 0 < a^-1 by rewrite invr_gt0.
have hJ := @scaled_subset_integral_transport R Y Y Leb Leb hLeb hLeb G a^-1
  (Ball (G y) (a * r)) (real_total_integrand (fun z => pairing (fv w z) Omega))
  (top (Push Q hQ) (G y) (a * r))%:E
  (can_inj (@slice_affine_similarity_cancel R 1 a b ha)) hInv hLebG hIW.
rewrite slice_scalar_ball_affine_preimage -EFinM in hJ.
have hJ' : is_measure_subset_integral Leb (Ball y r)
    (real_total_integrand (fun x => pairing (fv w (G x)) Omega))
    (a^-1 * top (Push Q hQ) (G y) (a * r))%:E.
  apply: (measure_integral_graph_equivalent _ hJ)=> x z.
  rewrite !partial_function_zero_extension_graph.
  by rewrite precompose_total_integrand_graph.
have hAlmost : measure_almost_everywhere_on Leb (Ball y r)
    (partial_function_agreement (real_total_integrand (fun x => pairing (fv w (G x)) Omega))
      (real_total_integrand (fun x => pairing (fv g x) Omega))).
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono hLeb _ hPair)=> x hx _.
  exists (pairing (fv g x) Omega)%:E; split; apply/real_total_integrand_graph; by rewrite ?hx.
have hFibre := @subset_integral_almost_agreement R Y Leb hLeb (Ball y r) _ _ _ hAlmost hJ'.
have hEq := EFin_inj (measure_integral_unique hFibre hIG).
by rewrite -hEq mulrA mulfV ?mul1r // gt_eqF.
Qed.
End SliceScalarBallAffine.
