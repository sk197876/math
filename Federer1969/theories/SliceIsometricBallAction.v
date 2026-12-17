(** Federer (1969), 4.3.20, pp. 460–461. A Euclidean target
    isometry carries the ball action to the corresponding ball
    action multiplied by its orientation sign. Use the actual
    top-degree density of 4.1.25–4.1.26, p. 383. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanLinearMaps EuclideanHausdorffLebesgue
  HausdorffMeasure HausdorffIsometryMeasurability
  ExteriorGrading AlternatingPairing CurrentSpaces CurrentCoefficientNorms CurrentDensityAction
  CompactSummableMultivectors CompactSummableFieldLaws CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CompactSummableAmbientFieldRepresentative
  CompactSummableFullCurrentAction CurrentLipschitzLebesgueActionDensity FlatCurrentsUP
  CurrentTopFlatDensity
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  MetricClosedBalls LipschitzUP LipschitzBasic MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUniqueness MeasureSubsetIntegral MeasureDensity MeasurePushforward
  MeasureScaleIntegral MeasureIntegralGraphEquivalence PartialZeroExtension
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition SummableRealFunctionUP
  NumericalSum NumericalSumSingleSupport ScaledSubsetIntegralTransport CovariantMeasureImage
  SubsetIntegralAlmostAgreement EllipticFiniteTestIntegrals
  MapSliceBallForm MapSliceTopAction SlicePropertiesDegreeDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIsometricBallAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT := (real_norm_metric_space hN).
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT Y).
Local Notation hFull := (fun x : Y => fun _ : True => @norm_full_domain_interior R Y N x).
Local Notation C := (@current_space R h2 n Full hFull n).
Local Notation Flat := (@is_flat_current R h2 n n Full hFull).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation V := (exterior_power Y n).
Local Notation VN := (@current_vector_mass R h2 n n).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n n).
Local Notation Ω := (@map_slice_volume_form R h2 n).
Local Notation fv := (@compact_summable_field_value R YT V VN hVN Leb hLeb).
Local Notation Ball y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation top Q y r := (@map_slice_top_action R h2 n Q (map_slice_ball_form h2 y r)).
Variables G Gi : Y -> Y.
Hypotheses (hLeft : cancel G Gi) (hRight : cancel Gi G).
Hypothesis hDist : forall x y, @mdist R YT (G x) (G y) = @mdist R YT x y.
Hypothesis hGL : @is_metric_lipschitz R YT YT Full G.
Local Notation hG := (@metric_lipschitz_is_local R YT YT Full G hGL).
Variable σ : R.
Hypothesis hSign : forall x (D : Hom Y Y), has_norm_differential N N Full G x D ->
  Num.sg (@euclidean_det R n (hom_as_linear D)) = σ.
Local Notation Range := (fun (_ : Y) (_ : True) => (Logic.I : True)).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n n n Full Full
  hFull hFull G Range hG).

Local Lemma isometric_ball_preimage y r : G @^-1` Ball (G y) r = Ball y r.
Proof.
apply/seteqP; split=> x.
- by change (mdist (G y : YT) (G x : YT)<=r -> mdist (y : YT) (x : YT)<=r); rewrite hDist.
- by change (mdist (y : YT) (x : YT)<=r -> mdist (G y : YT) (G x : YT)<=r); rewrite hDist.
Qed.

Local Lemma isometric_ball_measure : measure_pushforward G Leb = Leb.
Proof.
have hI x y : @mdist R YI (G x) (G y) = @mdist R YI x y.
  have h := hDist x y.
  by rewrite !inner_metric_distanceE; move: h; rewrite !real_norm_metric_distanceE.
have hH := @hausdorff_bijective_isometry_pushforward R YI YI G Gi hLeft hRight hI n.
have eH : @hausdorff_measure R YI n = Leb.
  by apply: funext=> B; exact: (euclidean_hausdorff_spherical_lebesgue B).1.
by rewrite eH in hH.
Qed.

(** Source for [slice_isometric_ball_action]: the sign change
    under target reflection in Federer 4.3.20, p. 460, and the
    target translation on p. 461. *)
Theorem slice_isometric_ball_action (Q : C) (hQ : Flat Q) y r :
  top (Push Q hQ) (G y) r = σ * top Q y r.
Proof.
have [xi hXi] := (@current_top_flat_density R h2 n Full hFull Q).1 hQ.
have [g [hg _]] := @compact_summable_ambient_field_representative R h2 n n xi.
pose raw := @compact_summable_multivector_ambient_value R h2 n n Full hFull xi.
have [w [hExt hAct]] := @slice_degree_density_field R h2 n G hGL xi.
have hActQ : @is_current_density_action R h2 n n Leb (fv w) (Push Q hQ).
  have hEq := @current_flat_lipschitz_pushforward_congruence R h2 n n n Full Full
    hFull hFull G Range hG Q _ hQ
    (@current_lipschitz_lebesgue_action_density_flat R h2 n n Full hFull xi) hXi.
  by rewrite hEq; exact hAct.
have hDG : @is_current_density_action R h2 n n Leb (fv g) Q.
  rewrite hg hXi; exact: compact_summable_full_current_action.
pose P := [set z | exists v : Y -> \bar R,
  (forall x, G x = z -> exists D : Hom Y Y, has_norm_differential N N Full G x D /\
    v x = (Num.sg (@euclidean_det R n (hom_as_linear D)) * pairing (raw x) Ω)%:E) /\
  numerical_sum [set x | G x = z] v = Some (pairing (fv w z) Ω)%:E].
have hGood : measure_almost_everywhere Leb P := @slice_degree_density_fibre R h2 n G hGL xi (fv w) Ω hExt.
have hGoodG : measure_almost_everywhere Leb (G @^-1` P).
  rewrite /measure_almost_everywhere.
  change ((measure_pushforward G Leb) (~` P) = 0%E).
  by rewrite isometric_ball_measure; exact hGood.
have hPair : measure_almost_everywhere Leb
    [set x | pairing (fv w (G x)) Ω = σ * pairing (fv g x) Ω].
  apply: (measure_almost_everywhere_mono hLeb _ hGoodG)=> x [v [hv hs]].
  have hSing := @numerical_sum_single_support R Y [set z | G z = G x] v x (erefl _).
  have hInj := can_inj hLeft.
  have hs' : numerical_sum [set z | G z = G x] v = Some (v x).
    apply: hSing=> z hz.
    have hEq : G z = G x := hz.
    by rewrite (@hInj _ _ hEq) eqxx.
  have [D [hD hVal]] := hv x (erefl _).
  rewrite hs' in hs; case: hs=> hValue.
  apply: EFin_inj.
  by rewrite -hValue hVal (@hSign x D hD) hg.
have hIW := @map_slice_ball_subset_integral R h2 n (Push Q hQ) w (G y) r hActQ.
have hIG := @map_slice_ball_subset_integral R h2 n Q g y r hDG.
have hLebG : measure_pushforward G Leb = measure_scale 1 Leb.
  rewrite isometric_ball_measure; by apply: funext=> B; rewrite /measure_scale mul1e.
have hJ := @scaled_subset_integral_transport R Y Y Leb Leb hLeb hLeb G 1
  (Ball (G y) r) (real_total_integrand (fun z => pairing (fv w z) Ω))
  (top (Push Q hQ) (G y) r)%:E (can_inj hLeft) ltr01 hLebG hIW.
rewrite isometric_ball_preimage mul1e in hJ.
have hJ' : is_measure_subset_integral Leb (Ball y r)
    (real_total_integrand (fun x => pairing (fv w (G x)) Ω)) (top (Push Q hQ) (G y) r)%:E.
  apply: (measure_integral_graph_equivalent _ hJ)=> x z.
  by rewrite !partial_function_zero_extension_graph precompose_total_integrand_graph.
have hAlmost : measure_almost_everywhere_on Leb (Ball y r)
    (partial_function_agreement (real_total_integrand (fun x => pairing (fv w (G x)) Ω))
      (real_total_integrand (fun x => σ * pairing (fv g x) Ω))).
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono hLeb _ hPair)=> x hx _.
  exists (σ * pairing (fv g x) Ω)%:E; by split; apply/real_total_integrand_graph; rewrite ?hx.
have hNew := @subset_integral_almost_agreement R Y Leb hLeb (Ball y r) _ _ _ hAlmost hJ'.
have hOld := @elliptic_test_subset_integral_scale R Y Leb hLeb (Ball y r) _ _ σ hIG.
exact: EFin_inj (measure_integral_unique hNew hOld).
Qed.
End SliceIsometricBallAction.
