(** Federer (1969), 4.5.6, pp. 478–479. The change to an orthogonal
    frame carries the constant-density current by the original
    exterior map and the actual image of the measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness ExteriorGrading ExteriorMaps AlternatingPairing
  AlternatingDual
  CurrentSpaces CurrentOpenDensityActionUP CurrentEuclideanLinearSmooth
  CurrentProperSupport CurrentPushforwardUP CurrentPushforwardSealed
  SmoothFormPullbackSealed SmoothFormPullbackUP SmoothTestSpaces
  MeasureUP MeasureIntegralUP MeasureIntegralAlmostEquality MeasureAlmostUP
  MeasureAlmostBasic MeasurePushforward SummableRealFunctionUP
  RadonWeightedPushforwardIntegral GaussGreenLinearPullbackTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenLinearDensityImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables U V : set X.
Hypothesis (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Local Notation C A hA := (@current_space R h2 n A hA j).
Local Notation sv A hA := (@current_smooth_value R h2 n A hA j).
Local Notation tv A hA := (@current_test_value R h2 n A hA j).
Local Notation act A hA := (@current_value R h2 n A hA j).
Local Notation hE := (@current_smooth_space_laws R h2 n V hV j).

Variables (q g : Hom X X).
Hypothesis hGQ : cancel q g.
Hypothesis (hImage : forall x, U x -> V (q x)) (hBack : forall x, V x ->
  U (g x)).
Local Notation hClass := (@current_euclidean_linear_smooth R n n q U hU).
Local Notation pull := (@SmoothFormPullback.operator R h2 n n j U V hU hV
  q hImage hClass).

(** Source for [gauss_green_linear_density_image]: the actual
    original pushforward has the transformed constant field and
    image measure. This applies both to Lebesgue measure and the
    Hausdorff measure on the tangent plane in 4.5.6. *)
Theorem gauss_green_linear_density_image (T : C U hU) (mu : set X -> \bar R)
    (u : exterior_power X j)
    (hProper : @is_current_proper_on_support R h2 n n j U hU V T q hImage) :
  is_measure mu -> measure_almost_everywhere mu U ->
  @is_open_current_density_action R h2 n j U hU mu (fun _ => u) T ->
  @is_open_current_density_action R h2 n j V hV (measure_pushforward q mu)
    (fun _ => exterior_power_map (hom_as_linear q) j u)
    (@CurrentPushforward.value R h2 n n j U V hU hV T q hImage hClass hProper).
Proof.
move=> hm hCarried hAct phi.
have [psi hPsi] := @gauss_green_linear_pullback_test R h2 n j
  U V hU hV q g hGQ hImage hBack phi.
have hReplace : @is_current_pullback_test_replacement R h2 n n j U V hU hV
    T q hImage hClass phi psi.
  have hOpenU : @open XT U.
    rewrite openE=> x hx.
    exact ((@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx)).
  exists U; split; first exact hOpenU.
  split; first by move=> x [hx _].
  by split; [exact: subset_refl|exact: hPsi].
rewrite (@CurrentPushforward.laws R h2 n n j U V hU hV T q hImage hClass hProper
  phi psi hReplace).
pose a x := pairing (exterior_power_map (hom_as_linear q) j u) (tv V hV phi x).
have e x : U x -> pairing u (tv U hU psi x) = a (q x).
  move=> hx; rewrite hPsi // /a.
  have hL := @SmoothFormPullback.laws R h2 n n j U V hU hV q hImage hClass.
  rewrite (@smooth_form_pullback_values R n n j U V
    (@current_smooth_space R h2 n V hV j) (@current_smooth_space R h2 n U hU j)
    (sv V hV) (sv U hU) q pull hL (smooth_test_inclusion hE phi) x q hx
    (@current_euclidean_linear_differential R n n q U hU x hx)).
  exact: A_m_dual_pairing.
have hOriginal : is_measure_integral mu (real_total_integrand (fun x =>
  a (q x)))
    (act U hU T psi)%:E.
  apply: (measure_integral_almost_equal hm (hAct psi)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hCarried)=> x hx.
  exists (a (q x))%:E; by split; rewrite real_total_integrand_graph ?e.
exact: (@real_total_pushforward_integral_iff R X X mu hm q a hOriginal.1
  (act U hU T psi)%:E).1 hOriginal.
Qed.
End GaussGreenLinearDensityImage.
