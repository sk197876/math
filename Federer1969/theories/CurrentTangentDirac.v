(** Federer (1969), 4.3.17(1), p. 457. The rescaling of a
    zero-degree point current is the original point current at
    the origin, and its geometric tangent cone is the singleton. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdditiveGroup RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness TangentConeUP
  TangentConeBasic TangentSingleton CurrentSpaces CurrentDirac
  CurrentPushforwardSealed CurrentPushforwardDirac CurrentTranslations
  CurrentDilation PointMassMeasure MeasureUP MeasureRestriction
  MeasureScaleIntegral
  MetricDensities MetricClosedBalls PositiveRadiusLimitCongruence
  PartialFunctionUP MeasureApproximateTangentUP CurrentTangentRescaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDirac.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation delta := (@dirac_current R h2 n Full hFull).
Local Notation hIm := (fun (_ : X) (_ : True) => (Logic.I : True)).
Variable b : X.

(** Source for [current_tangent_rescale_dirac]:
    The original 4.1.7 pushforward sends a point current to its image point
    under each of the two rescalings in 4.3.17. This supports Federer
    4.3.17(1), pp. 457–458. *)
Lemma current_tangent_rescale_dirac r (hr : 0 < r) c :
  @current_tangent_rescale R h2 n 0%N b r hr (c *: delta b) = c *: delta 0.
Proof.
have hLinear := @current_tangent_rescale_linear R h2 n 0%N b r hr c (delta b) 0.
rewrite addr0 current_tangent_rescale_zero addr0 in hLinear.
rewrite hLinear; congr (c *: _).
rewrite /current_tangent_rescale.
pose tr := @euclidean_translation R n (-b).
pose hTr := @current_translation_smooth R n (-b).
have eTr : @current_translation_pushforward R h2 n 0%N (-b) (delta b) = delta 0.
  rewrite /current_translation_pushforward.
  pose hProper := @current_point_support_proper R h2 n n Full Full
    hFull b Logic.I tr hIm.
  rewrite (Prop_irrelevance (@current_translation_proper R h2 n 0%N (-b)
    (delta b)) hProper).
  rewrite (@current_pushforward_dirac R h2 n n Full Full hFull hFull
    b Logic.I tr hIm hTr).
  by rewrite /tr /euclidean_translation addNr.
rewrite eTr /current_dilation.
pose f := @current_dilation_map R n r.
pose hf := @current_dilation_smooth R n r.
pose hDilIm := @current_dilation_image R n r.
pose hProper := @current_point_support_proper R h2 n n Full Full
  hFull 0 Logic.I f hDilIm.
rewrite (Prop_irrelevance (@current_dilation_proper R h2 n 0%N r hr (delta 0))
  hProper).
rewrite (@current_pushforward_dirac R h2 n n Full Full hFull hFull
  0 Logic.I f hDilIm hf).
by rewrite /f current_dilation_mapE scaler0.
Qed.

(** Source for [current_tangent_positive_atom]:
    A positive atom has the literal degree-zero metric density and
    approximate tangent cone, by 2.10.19 and 3.2.16. This supports Federer
    4.3.17(1), pp. 457–458. *)
Lemma current_tangent_positive_atom d : 0 < d ->
  let mu := measure_scale d (@point_mass R XT b) in
  partial_function_graph (@metric_density R XT 0%N mu) b d%:E /\
  measure_approximate_tangent_cone hNX mu 0%N b = [set 0].
Proof.
move=> hd mu.
have hBall r (hr : 0 < r) : metric_closed_ball (b : XT) r b.
  by rewrite /metric_closed_ball /= mdistxx; exact: ltW hr.
have hMass A : forall r, 0 < r ->
    @metric_ball_density R XT 0%N (measure_restrict mu A) b r =
    (if pselect (A b) then d%:E else 0%E).
  move=> r hr; rewrite metric_ball_density_zero_degree
    /measure_restrict /mu /measure_scale.
  case: (pselect (A b))=> hb.
  - rewrite point_mass_in ?mule1; [reflexivity|exact: (conj hb (hBall r hr))].
  rewrite point_mass_out ?mule0; [reflexivity|exact: (fun hx => hb hx.1)].
have hDensity A :
    partial_function_graph (@metric_density R XT 0%N (measure_restrict mu A))
      b (if pselect (A b) then d%:E else 0%E).
  pose c : \bar R := if pselect (A b) then d%:E else 0%E.
  have [hU hL] := @positive_radius_limits_congr R
    (@metric_ball_density R XT 0%N (measure_restrict mu A) b)
    (fun _ => c) (hMass A).
  change (@upper_metric_density R XT 0%N (measure_restrict mu A) b = c /\
    @lower_metric_density R XT 0%N (measure_restrict mu A) b = c).
  rewrite /upper_metric_density /lower_metric_density hU hL.
  exact: (@positive_radius_limits_constant R c).
split.
- have e : measure_restrict mu setT = mu.
    by apply: funext=> A; rewrite /measure_restrict setTI.
  have := hDensity setT.
  rewrite e; case: (pselect (@setT X b))=> [hY|hN].
  - by [].
  by exfalso; exact (hN Logic.I).
apply/seteqP; split=> v.
- move=> hv; rewrite -(@norm_tangent_singleton R X NX hNX b).
  apply: hv.
  have := hDensity (~` [set b]).
  case hChoice: (pselect ((~` [set b]) b))=> [hNo|hYes].
  - by exfalso; exact (hNo erefl).
  by [].
move=> -> A hA.
have hAb : A b.
  apply: contrapT => hn.
  move: (hDensity (~` A)).
  case hChoice: (pselect ((~` A) b))=> [hY|hNo] hD.
  - have e := partial_function_single_valued hD hA.
    by move: hd; rewrite -lte_fin e ltxx.
  exact (hNo hn).
apply: (@norm_tangent_zero_closure R X NX hNX A b).2.
exact: subset_closure hAb.
Qed.
End CurrentTangentDirac.
