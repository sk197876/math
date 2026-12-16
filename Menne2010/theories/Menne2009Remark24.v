(** Menne (2009), “Some applications of the isoperimetric inequality for
    integral varifolds”, Adv. Calc. Var. 2, Remark 2.4, p. 256, and Menne
    (2010), Definition 3.3, p. 380.

    Remark 2.4 states: taking m = 0 and μ = L^n ⌞ B̄^n_1(0) yields
    γ_n ≥ ω_n^{-1/n}/n. The remark gives no computation. Let n ≥ 1 and
    B̄ = B̄(0, 1) ⊆ R^n. The varifold μ is v(B̄) of Allard 3.5 with k = n.
    Since G(n, n) = {1_{R^n}}, its weight is H^n ⌞ B̄ = L^n ⌞ B̄ (Federer
    2.10.35), and μ(R^n) = ω_n. For |x| < 1 and 0 < r < 1 - |x| one has
    μ B̄(x, r) = ω_n r^n, hence θ^n(μ, x) = 1 and
    μ({θ^n(μ, ·) ≥ 1}) ≥ ω_n. For a test field g with |g| ≤ 1, the
    divergence theorem on the ball gives
    δμ(g) = ∫_B̄ div g dL^n = ∫_{∂B̄} x • g(x) dH^{n-1} x ≤ H^{n-1}(∂B̄) = n ω_n,
    hence ‖δμ‖(R^n) ≤ n ω_n. The inequality of 2.2 with a constant γ
    gives ω_n ≤ γ ω_n^{1/n} n ω_n, that is γ ≥ ω_n^{-1/n}/n
    ([menne2009_2_4]).

    The divergence theorem on the ball is used coordinatewise in the form
    of the Federer library for 5.2.8(1), p. 544, derived there from the
    Gauss–Green action of 4.1.31, pp. 391–392:
    [scalar_ball_boundary_flux] for n ≥ 2, and
    [scalar_line_ball_derivative_integral] with
    [scalar_line_boundary_integral] for n = 1.
    [compact_scalar_test_replacement] passes from a smooth function to a
    test form, and H^{n-1}(∂B̄) = n ω_n is [hausdorff_unit_sphere_mass].

    Representation. The property of 2.2 in codimension 0 concerns
    varifolds in R^{n+0}; [menne2009_unit_ball_varifold_exists] states the
    example for every ambient dimension N = n. Remark 2.4 is stated for
    every γ with the property in codimension 0
    ([menne2009_2_4_statement], Menne2009IsoperimetricStatement.v).
    [menne_3_3_gamma_properties] combines 2.4 with [menne2009_2_2] through
    [menne_3_3_gamma_spec]: the γ_n of Menne (2010), 3.3, is a positive
    real number, has the property of 3.3 in every codimension, is the
    least such number, and satisfies γ_n ≥ ω_n^{-1/n}/n.

    Divergences: none in the statements. The computation behind “yields”
    is supplied as above; only the bounds ‖δμ‖(R^n) ≤ n ω_n and
    μ({θ^n(μ, ·) ≥ 1}) ≥ ω_n are proved, the equalities not being needed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets
  reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormClassOneUP NormRegularity NormRegularityLinearMaps ProductInnerDifferential InnerNorm
  InnerNormInequalities InnerMetric HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct HomInnerCoordinates CoordinateProjection
  EuclideanScalarCoordinateMaps EuclideanOneCoordinate MetricClosedBalls MetricDensities
  PositiveRadiusLimits PositiveRadiusLimitBounds ExtendedRealBounds PartialFunctionUP MeasureUP
  MeasureBasic MeasureRestriction MeasureAlmostUP HausdorffMeasure BorelRegularMeasureUP
  TopologicalBorel RealMetricBackground BorelFunctionUP BorelFunctionBasic
  EuclideanNormClosedBalls EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume EuclideanMeasureEqualities EuclideanSphereNull
  EuclideanSphereMeasurable EuclideanBallGaussGeometry HausdorffUnitSphereMass RectifiableSetUP
  EuclideanLipschitzRectifiableImage LipschitzUP NonnegativeSum NonnegativeSumSupport
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness SummableRealFunctionUP
  RealSubsetIntegralAgreement SubsetIntegralNullReplacement SubsetIntegralUpperConstant
  EllipticFiniteTestIntegrals RestrictedIntegralIdentity
  AlternatingForms AlternatingZero CurrentCoefficientNorms CurrentSpaces CurrentZeroCovectorMaps
  SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport SmoothCompactSet
  CompactCoordinateTest ScalarLineAnnularBoundary ScalarBallBoundaryFlux
  ScalarBallAnnularBoundary ExtendedPositivePower RealPower RealPowerContinuity.
From Allard Require Import AllardOrthogonalProjectors AllardOrthogonalComplement AllardGrassmann
  AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold AllardTangentMeasurability
  AllardRectifiabilityEquivalence AllardRectifiableSeries AllardFirstVariation
  AllardFirstVariationFunctional.
From Menne2010 Require Import DensityLowerBoundStatement Menne2009IsoperimetricStatement
  Menne2009Isoperimetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallFlux.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable m : nat.
Local Notation n := m.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation TE := (@current_test_space R h2 n Full hFull 0).
Local Notation theta := (@current_test_value R h2 n Full hFull 0).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) m).
Local Notation B := (@metric_closed_ball R T 0 1).
Local Notation S := [set w : X | NX w = 1].
Local Notation e i := (@coordinate_basis R n i).
Local Notation NXd d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNXd d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Bd d := (@metric_closed_ball R (real_norm_metric_space (hNXd d)) 0 1).

(** Source for [menne2009_ball_test_flux]: Federer 5.2.8(1), p. 544, the
    single-ball formula behind the first equality there: for a test 0-form
    θ, ∫_{B̄(0,1)} D_i θ dL^n = ∫_{∂B̄(0,1)} x_i θ(x) dH^{n-1} x. Case n = 1
    from [scalar_line_ball_derivative_integral] and
    [scalar_line_boundary_integral]; case n ≥ 2 from
    [scalar_ball_boundary_flux], the sphere being L^n null. Supporting
    lemma for Menne (2009), 2.4. *)
Lemma menne2009_ball_test_flux (i : 'I_n) (phi : TE)
    (D : X -> Hom X R^o) :
  is_norm_class_one_field NX NS Full (fun x => zero_form_value (theta phi x)) D ->
  exists a : R,
    is_measure_subset_integral mu B (real_total_integrand (fun w => D w (e i))) a%:E /\
    is_measure_subset_integral H S
      (real_total_integrand (fun w : X => w i * zero_form_value (theta phi w))) a%:E.
Proof.
case: m i phi D=> [|k] i phi D hD.
- rewrite (ord1 i).
  pose f x := zero_form_value (@current_test_value R h2 1
    (fun _=>True) (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R 1)) x) 0 phi x).
  pose hE := @current_smooth_space_laws R h2 1
    (fun _=>True) (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R 1)) x) 0.
  have [K hK] := smooth_test_support_bound hE phi.
  have hOff x : ~ smooth_compact_carrier K x -> f x = 0.
    move=> hx.
    have hZero := (smooth_function_compact_support_iff hE K (smooth_test_inclusion hE phi)).1 hK.
    change (@current_zero_form_coefficient R 1
      (smooth_test_value hE phi x) = 0).
    by rewrite /smooth_test_value (hZero x hx) linear0.
  exists (f (@euclidean_one_embed R 1) - f (@euclidean_one_embed R (-1))); split.
  + exact: (@scalar_line_ball_derivative_integral R f D K hD hOff 1 ltr01).
  + apply: real_subset_integral_agreement (scalar_line_boundary_integral f ltr01).
    by move=> w hw; rewrite hw invr1 mul1r.
- have [a [hOpen hFlux]] := @scalar_ball_boundary_flux R h2 k 1 i phi D ltr01 hD.
  exists a; split.
  + apply: (subset_integral_null_replacement (euclidean_lebesgue_is_measure R k.+2)
      (@euclidean_sphere_null R k.+1 1 ltr01) _ hOpen).
    move=> w hNot; split.
    * move=> hw; change (NXd k.+2 (0 - w) <= 1).
      by rewrite sub0r (real_seminorm_negate (hNXd k.+2).1); exact: ltW hw.
    * move=> hw; case: (pselect (NXd k.+2 w < 1))=> // hMissing.
      exfalso; apply: hNot.
      have hShell : (Bd k.+2 `\` [set x | NXd k.+2 x < 1]) w := conj hw hMissing.
      by move: hShell; rewrite (@euclidean_origin_ball_shell R k.+1 1).
  + rewrite (@euclidean_norm_hausdorff_measureE R k.+2 k.+1) in hFlux.
    apply: real_subset_integral_agreement hFlux.
    by move=> w _; rewrite invr1 mul1r.
Qed.

(** Source for [menne2009_ball_flux]: the formula of
    [menne2009_ball_test_flux] for every smooth function f with its
    differential D, through the cutoff of [compact_scalar_test_replacement]
    equal to f near B̄(0, 1). Supporting lemma for Menne (2009), 2.4. *)
Lemma menne2009_ball_flux (i : 'I_n) (f : X -> R^o) (D : X -> Hom X R^o) :
  norm_class_all_orders hNX (@scalar_absolute_value_norm R) Full f ->
  (forall x, has_norm_differential NX NS Full f x (D x)) ->
  exists a : R,
    is_measure_subset_integral mu B (real_total_integrand (fun w => D w (e i))) a%:E /\
    is_measure_subset_integral H S (real_total_integrand (fun w : X => w i * f w)) a%:E.
Proof.
move=> hClass hD.
pose K := @Build_smooth_compact_set R X NX hNX Full B
  (fun _ _ => Logic.I) (@euclidean_norm_closed_ball_compact R n 0 1).
have [phi [P [hP hOn]]] := @compact_scalar_test_replacement R h2 n f D K hClass hD.
have [a [hBall hSphere]] := @menne2009_ball_test_flux i phi P hP.
have hSB x : S x -> B x.
  move=> hx; change (NX x = 1) in hx.
  by change (NX (0 - x) <= 1); rewrite sub0r (real_seminorm_negate hNX.1) hx.
exists a; split.
- apply: real_subset_integral_agreement hBall.
  by move=> x hx; rewrite (hOn x hx).2.
- apply: real_subset_integral_agreement hSphere.
  by move=> x hx; rewrite (hOn x (hSB x hx)).1.
Qed.
End UnitBallFlux.

Section UnitBallVarifold.
Variable R : realType.
Variable m : nat.
Local Notation n := m.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation RnM := (inner_metric_space ip).
Local Notation HK := (@hausdorff_measure R RnM n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation E := (@metric_closed_ball R RnM 0 1).
Local Notation V := (@set_varifold R n n E).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation GA := (projection_grassmann R n n).
Local Notation GB := (grassmann_bundle R n n).
Local Notation e i := (@coordinate_basis R n i).

(** Source for [menne2009_grassmann_top_identity]: Allard 2.3, p. 422:
    G(n, n) = {1_{R^n}}, since 1_{R^n} - S ∈ G(n, 0) (Allard 2.3, [allard_2_3_perp])
    and the only member of G(n, 0) is 0. Supporting lemma. *)
Lemma menne2009_grassmann_top_identity (S : GA) (x : X) : (set_val S : Hom X X) x = x.
Proof.
have hS := projection_grassmannP S.
have := orthogonal_projector_perp_is_orthogonal_projector (leqnn n) hS.
rewrite subnn=> /orthogonal_projector_frame [u [_ hu]].
have := orthogonal_projector_perpE (set_val S : Hom X X) x.
rewrite hu frame_projectorE big_ord0=> /eqP; rewrite eq_sym subr_eq0=> /eqP.
by [].
Qed.

(** Source for [menne2009_top_first_variation_integrand]: Allard 4.2(1),
    p. 434: for k = n the integrand Dg(x) • S of δV(g) equals
    trace Dg(x) = Σ_i ⟨e_i, Dg(x)(e_i)⟩ at every (x, S) ∈ G_n(R^n).
    Supporting lemma. *)
Lemma menne2009_top_first_variation_integrand (Dg : X -> Hom X X) (z : GB) :
  simplified_first_variation_integrand Dg z = \sum_i (Dg z.1 (e i)) i.
Proof.
rewrite /simplified_first_variation_integrand.
rewrite (hom_inner_orthonormal_sum ip ip hbn hbn (@coordinate_basis_orthonormal R n)).
apply: eq_bigr=> i _.
by rewrite menne2009_grassmann_top_identity euclidean_inner_basis.
Qed.

(** Source for [menne2009_hausdorff_top_lebesgue]: Federer 2.10.35,
    p. 197: H^n = L^n on R^n. Supporting lemma. *)
Lemma menne2009_hausdorff_top_lebesgue : HK = Leb.
Proof. by apply: funext=> A; exact: (federer_2_10_35 (leqnn n) (lexx 1%E) A).2.1. Qed.

(** Source for [menne2009_unit_ballE]: B̄(0, 1) = {x : |x| ≤ 1}.
    Supporting lemma. *)
Lemma menne2009_unit_ballE : E = [set x : RnM | NX x <= 1].
Proof.
apply/seteqP; split=> x;
  by rewrite /metric_closed_ball /= inner_metric_distanceE sub0r (real_seminorm_negate hNX.1).
Qed.

(** Source for [menne2009_unit_ball_measurable]: B̄(0, 1) is closed,
    hence H^n measurable. Supporting lemma. *)
Lemma menne2009_unit_ball_measurable : measure_measurable HK E.
Proof.
have [hHm hHr] := @hausdorff_measure_laws R n n.
apply: (borel_regular_borel_measurable hHm hHr).
exact/closed_borel_set/metric_closed_ball_closed.
Qed.

(** Source for [menne2009_unit_ball_hausdorff]: H^n(B̄(0, 1)) =
    L^n(B̄(0, 1)) = ω_n. Supporting lemma. *)
Lemma menne2009_unit_ball_hausdorff : HK E = omega%:E.
Proof.
rewrite menne2009_hausdorff_top_lebesgue euclidean_closed_ball_normalized_volume ?ler01 //.
by rewrite expr1n mulr1.
Qed.

(** Source for [menne2009_unit_ball_locally_rectifiable]: Allard 3.5,
    p. 431: B̄(0, 1) is H^n measurable and (H^n, n) rectifiable, being the
    image of itself under the identity map. Supporting lemma. *)
Lemma menne2009_unit_ball_locally_rectifiable : @is_locally_rectifiable_set R n n E.
Proof.
apply: measure_rectifiable_locally_rectifiable; first exact: menne2009_unit_ball_measurable.
split; last by rewrite menne2009_unit_ball_hausdorff ltry.
split; first exact: hausdorff_measure_is_measure.
exists E; split.
- have := @euclidean_lipschitz_image_countably_rectifiable R n RnM E id.
  rewrite image_id; apply; exists 1; split=> //; split=> // x y _ _.
  by rewrite mul1r.
- by rewrite /measure_almost_included setDv measure_empty //; exact: hausdorff_measure_is_measure.
Qed.

(** Source for [menne2009_unit_ball_varifold_rectifiable]: Allard 3.5,
    p. 431: v(B̄(0, 1)) ∈ RV_n(R^n), with the single coefficient 1.
    Supporting lemma for the μ of Menne (2009), 2.4. *)
Lemma menne2009_unit_ball_varifold_rectifiable : @is_rectifiable_varifold R n n V.
Proof.
have hE := menne2009_unit_ball_locally_rectifiable.
have hHm := @hausdorff_measure_is_measure R RnM n.
split; first exact: set_varifold_is_varifold.
pose F i : set RnM := if i == 0%N then E else set0.
have hF i : @is_locally_rectifiable_set R n n (F i).
  by rewrite /F; case: eqP=> _; [exact: hE|exact: empty_locally_rectifiable].
exists (fun=> 1), F, (fun i => @set_varifold R n n (F i)); split=> //.
- by move=> i; exact: set_varifold_set_varifold (hF i).
- move=> A; rewrite (@nonnegative_sum_single_support _ _ _ _ 0%N) //.
  + by rewrite /F eqxx mul1e.
  + by rewrite mul1e; exact: measure_nonnegative hHm _.
  + move=> i _ /negbTE hi; rewrite /F hi mul1e /set_varifold.
    have -> : @set_varifold_preimage R n n set0 A = set0.
      by apply/seteqP; split=> x // [].
    exact: measure_empty.
Qed.

(** Source for [menne2009_unit_ball_weight]: ‖v(B̄)‖ = H^n ⌞ B̄, which is
    L^n ⌞ B̄, the μ of Menne (2009), 2.4. Supporting lemma. *)
Lemma menne2009_unit_ball_weight : varifold_weight V = measure_restrict HK E.
Proof. exact: set_varifold_weight menne2009_unit_ball_locally_rectifiable. Qed.

(** Source for [menne2009_unit_ball_mass]: μ(R^n) = ω_n. Supporting
    lemma. *)
Lemma menne2009_unit_ball_mass : varifold_weight V setT = omega%:E.
Proof.
by rewrite menne2009_unit_ball_weight /measure_restrict setIT menne2009_unit_ball_hausdorff.
Qed.


(** Source for [menne2009_unit_ball_density]: Federer 2.10.19, p. 181: if
    |x| < 1, then μ B̄(x, r) = ω_n r^n for 0 < r < 1 - |x|, hence
    θ^n(μ, x) = 1. Supporting lemma. *)
Lemma menne2009_unit_ball_density (x : RnM) : NX x < 1 ->
  partial_function_graph (metric_density n (measure_restrict HK E)) x 1%E.
Proof.
move=> hx.
have hd : 0 < 1 - NX x by rewrite subr_gt0.
have hball r : 0 < r < 1 - NX x -> metric_ball_density n (measure_restrict HK E) x r = 1%E.
  case/andP=> hr hrd.
  have hsub : metric_closed_ball x r `<=` E.
    move=> y hy; rewrite menne2009_unit_ballE /=.
    move: hy; rewrite /metric_closed_ball /= inner_metric_distanceE=> hy.
    have := real_seminorm_triangle hNX.1 x (- (x - y)).
    rewrite (real_seminorm_negate hNX.1) opprB [x + (y - x)]addrC subrK.
    by move=> h; lra.
  have hpos := @metric_ball_density_denominator_positive R n r hr.
  rewrite /metric_ball_density /measure_restrict (setIidr hsub) menne2009_hausdorff_top_lebesgue.
  rewrite euclidean_closed_ball_normalized_volume ?ltW //.
  by rewrite inver (gt_eqF hpos) -EFinM mulfV ?gt_eqF.
pose f := metric_ball_density n (measure_restrict HK E) x.
have hup : (positive_radius_upper_limit f <= 1)%E.
  by apply: (positive_radius_upper_eventual_bound hd)=> r hr; rewrite /f hball.
have hlow : (1 <= positive_radius_lower_limit f)%E.
  apply: le_trans (positive_radius_lower_ge_level f hd).
  by apply: extended_real_inf_greatest=> _ [r [hr ->]]; rewrite /f hball.
have hord := positive_radius_limits_ordered f.
rewrite metric_density_graph /upper_metric_density /lower_metric_density -/f.
split; apply/le_anti/andP; split.
- exact: hup.
- exact: le_trans hlow hord.
- exact: le_trans hord hup.
- exact: hlow.
Qed.

(** Source for [menne2009_unit_ball_density_set]: ω_n ≤
    μ({x : θ^n(μ, x) ≥ 1}), since this set contains B̄ ∖ ∂B̄ and
    H^n(∂B̄) = L^n(∂B̄) = 0. Supporting lemma. *)
Lemma menne2009_unit_ball_density_set :
  (omega%:E <= varifold_weight V
    [set x | exists2 t, partial_function_graph (metric_density n (varifold_weight V)) x t &
      (1 <= t)%E])%E.
Proof.
rewrite menne2009_unit_ball_weight /measure_restrict.
have hHm := @hausdorff_measure_is_measure R RnM n.
have hS := @euclidean_norm_sphere_hausdorff_measurable R n n 1.
rewrite -menne2009_unit_ball_hausdorff (hS E).
have hnull : HK (E `&` [set x | NX x = 1]) = 0.
  apply/eqP; rewrite eq_le measure_nonnegative // andbT.
  rewrite -(@euclidean_sphere_null R m 1 ltr01) -menne2009_hausdorff_top_lebesgue.
  by apply: measure_mono=> // x [].
rewrite hnull add0e; apply: measure_mono=> // x [hE hS1]; split=> //.
exists 1%E=> //; apply: menne2009_unit_ball_density.
move: hE; rewrite menne2009_unit_ballE /= le_eqVlt=> /orP [/eqP h|//].
by exfalso; exact: hS1.
Qed.

Local Notation NS := (fun t : R^o => `|t|).
Local Notation dvi := (@simplified_first_variation_integrand R n n).

(** Source for [menne2009_unit_ball_first_variation_le]: Allard 4.2,
    p. 434, with Federer 5.2.8(1), p. 544: for a test field g with
    |g| ≤ 1, δμ(g) = Σ_i ∫_B̄ D_i g_i dL^n = ∫_{∂B̄} x • g(x) dH^{n-1} x
    ≤ H^{n-1}(∂B̄) = n ω_n. Supporting lemma. *)
Lemma menne2009_unit_ball_first_variation_le (g : X -> X) (Dg : X -> Hom X X) :
  first_variation_admissible setT g Dg -> first_variation V Dg <= n%:R * omega.
Proof.
move=> [hg _ hg1].
have h2 : (1 + 1 : R) != 0 by rewrite gt_eqF // addr_gt0 ?ltr01.
have hE := menne2009_unit_ball_locally_rectifiable.
have hV := set_varifold_is_varifold hE.
have hHm := @hausdorff_measure_is_measure R RnM n.
have hLm := euclidean_lebesgue_is_measure R n.
pose M i := @euclidean_scalar_coordinate_map R n i.
have hM i := @euclidean_scalar_coordinate_bounded R n i.
have hf i : norm_class_all_orders hNX (@scalar_absolute_value_norm R) (fun _ => True)
    (fun x => M i (g x)).
  rewrite /norm_class_all_orders=> k.
  apply: (@norm_class_postcompose_linear R X X R^o NX NX NS hNX hNX
    (@scalar_absolute_value_norm R) (fun _ => True) g (M i) k (hM i)).
  exact: first_variation_test_smooth hg k.
have hD i x : has_norm_differential NX NS (fun _ => True) (fun x => M i (g x)) x
    (hom_comp (M i) (Dg x)).
  apply: (@norm_differential_postcompose_linear R X X R^o NX NX NS hNX hNX
    (@scalar_absolute_value_norm R) (fun _ => True) g x (Dg x) (M i) (hM i)).
  exact: test_field_differential hg x.
have [a ha] := choice (fun i => @menne2009_ball_flux R h2 m i _ _ (hf i) (hD i)).
have hvol := elliptic_finite_test_subset_integrals_sum hLm (fun i => (ha i).1).
have hsph := elliptic_finite_test_subset_integrals_sum
  (@hausdorff_measure_is_measure R RnM m) (fun i => (ha i).2).
pose t x := \sum_i (Dg x (e i)) i.
have [S0 _] := @projection_grassmann_point R n n (leqnn n).
have hdvi : dvi Dg = fun z => t z.1.
  by apply: funext=> z; exact: menne2009_top_first_variation_integrand.
have ht : is_borel_function (t : RnM -> real_line_metric R).
  have -> : t = dvi Dg \o (fun x : RnM => ((x, (fun _ => S0) x) : GB)).
    by apply: funext=> x; rewrite /= hdvi.
  apply: borel_function_composition.
  + exact/graph_map_borel/continuous_borel_function/cst_continuous.
  + apply: continuous_borel_function.
    exact: (@first_variation_integrand_K R n n g Dg hg).1.
have hsub : is_measure_subset_integral HK E (real_total_integrand t) (\sum_i a i)%:E.
  rewrite menne2009_hausdorff_top_lebesgue.
  apply: (subset_integral_null_replacement hLm (measure_empty hLm)); last first.
    apply: real_subset_integral_agreement hvol.
    by move=> x _; apply: eq_bigr=> i _; rewrite hom_compE.
  move=> x _; rewrite menne2009_unit_ballE /=.
  by split=> h; [move: h; change (NX (0 - x) <= 1 -> NX x <= 1)|
    change (NX (0 - x) <= 1)]; rewrite sub0r (real_seminorm_negate hNX.1).
have hint : is_measure_integral V (real_total_integrand (dvi Dg)) (\sum_i a i)%:E.
  rewrite hdvi -(allard_3_1_weight_borel_integral hV ht) menne2009_unit_ball_weight.
  have hr := @restricted_integral_zero_extension_iff R RnM HK hHm E
    (real_total_integrand t) (\sum_i a i)%:E menne2009_unit_ball_measurable.
  exact: hr.2 hsub.
have -> : first_variation V Dg = \sum_i a i.
  by have [->] := measure_integral_unique (first_variation_integral hV hg) hint.
have hmass := @hausdorff_unit_sphere_mass R n (ltn0Sn m).
rewrite subn1 /= in hmass.
have hcomp x j : [set w : X | NX w = 1] x ->
    partial_function_graph (real_total_integrand (fun w : X => \sum_i w i * M i (g w))) x j ->
    (j <= 1%:E)%E.
  move=> hx hj; rewrite -((real_total_integrand_graph _ x j).1 hj) lee_fin.
  have -> : \sum_i x i * M i (g x) = euclidean_inner_product x (g x) by [].
  apply: le_trans (ler_norm _) _.
  apply: le_trans (inner_cauchy ip x (g x)) _.
  by rewrite hx mul1r; exact: hg1.
have := subset_integral_positive_constant_upper_bound (@hausdorff_measure_is_measure R RnM m)
  (@euclidean_norm_sphere_hausdorff_measurable R n m 1) ltr01 hcomp hsph.
by rewrite hmass mul1e lee_fin.
Qed.

(** Source for [menne2009_unit_ball_total_first_variation]: Allard 4.2,
    p. 435: ‖δμ‖(R^n) ≤ n ω_n. Supporting lemma. *)
Lemma menne2009_unit_ball_total_first_variation :
  (@total_first_variation R n n V setT <= (n%:R * omega)%:E)%E.
Proof.
rewrite total_first_variation_open; last exact: openT.
apply: ge_ereal_sup=> _ [g [Dg [hadm ->]]].
rewrite lee_fin; exact (menne2009_unit_ball_first_variation_le hadm).
Qed.

End UnitBallVarifold.

Section Remark24.
Variable R : realType.
Local Notation omega n := (euclidean_unit_ball_volume R n).

(** Source for [menne2009_unit_ball_varifold_exists]: Menne (2009),
    Remark 2.4, p. 256: the varifold μ = L^n ⌞ B̄^n_1(0), here v(B̄(0, 1)),
    stated in every ambient dimension N = n; it is rectifiable, has mass
    ω_n, ‖δμ‖(R^n) ≤ n ω_n, and μ({θ^n(μ, ·) ≥ 1}) ≥ ω_n. Supporting
    lemma. *)
Lemma menne2009_unit_ball_varifold_exists (m N : nat) : N = m.+1 ->
  exists V : set (grassmann_bundle R N m.+1) -> \bar R,
    [/\ @is_rectifiable_varifold R N m.+1 V,
      varifold_weight V setT = (omega m.+1)%:E,
      (@total_first_variation R N m.+1 V setT <= (m.+1%:R * omega m.+1)%:E)%E &
      ((omega m.+1)%:E <= varifold_weight V [set x | exists2 t,
        partial_function_graph (metric_density m.+1 (varifold_weight V)) x t & (1 <= t)%E])%E].
Proof.
move=> eN; subst N.
exists (@set_varifold R m.+1 m.+1
  (@metric_closed_ball R (inner_metric_space (@euclidean_inner_productP R m.+1)) 0 1)); split.
- exact: menne2009_unit_ball_varifold_rectifiable.
- exact: menne2009_unit_ball_mass.
- exact: menne2009_unit_ball_total_first_variation.
- exact: menne2009_unit_ball_density_set.
Qed.

(** Source for [menne2009_2_4]: Menne (2009), Remark 2.4, p. 256:
    “Taking m = 0, μ = L^n ⌞ B̄^n_1(0) yields γ_n ≥ ω_n^{-1/n}/n.” For every
    γ with the property of 2.2 in codimension 0. Direct formalisation. *)
Theorem menne2009_2_4 : menne2009_2_4_statement R.
Proof.
move=> [//|m] _ gamma hprop.
have [V [rect mass var dens]] := @menne2009_unit_ball_varifold_exists m (m.+1 + 0) (addn0 _).
have hom := (euclidean_unit_ball_volumeE R m.+1).2.
have hfin : (varifold_weight V setT < +oo)%E by rewrite mass ltry.
have hvfin : (total_first_variation V setT < +oo)%E.
  exact: le_lt_trans var (ltry _).
have hv0 : (0 <= total_first_variation V setT)%E by exact: total_first_variation_ge0 rect.1.
have [v ev] : exists v : R, total_first_variation V setT = v%:E.
  by move: hv0 hvfin; case: (total_first_variation V setT)=> // v _ _; exists v.
have hle := hprop V rect hfin hvfin.
rewrite mass ev /= -!EFinM in hle.
have hA := le_trans dens hle.
rewrite lee_fin in hA.
move: var hv0; rewrite ev !lee_fin=> hvle hv0.
pose p := real_power (omega m.+1) m.+1%:R^-1.
have hp : 0 < p by exact: real_power_strictly_positive.
have hn : 0 < m.+1%:R :> R by rewrite ltr0n.
have hg0 : 0 <= gamma.
  rewrite leNgt; apply/negP=> hg.
  have : gamma * p * v <= 0.
    rewrite -mulrA; apply: mulr_le0_ge0; first exact: ltW.
    by rewrite mulr_ge0 // ltW.
  by move=> h; have := le_trans hA h; rewrite leNgt hom.
have h1 : omega m.+1 <= gamma * (p * m.+1%:R) * omega m.+1.
  apply: le_trans hA _.
  have -> : gamma * (p * m.+1%:R) * omega m.+1 = gamma * p * (m.+1%:R * omega m.+1).
    by ring.
  by rewrite ler_wpM2l // mulr_ge0 // ltW.
have h2 : 1 <= gamma * (p * m.+1%:R).
  by rewrite -(ler_pM2r hom) mul1r.
rewrite real_power_negative_exponent // -/p -invfM -[(p * _)^-1]mul1r ler_pdivrMr //.
exact: mulr_gt0.
Qed.

(** Source for [menne_3_3_gamma_properties]: Menne (2010), Definition
    3.3, p. 380, with Menne (2009), 2.2, 2.3 and 2.4: γ_n is a positive
    real number with the property of 3.3 for every m ∈ N_0, it is the
    smallest such number, and γ_n ≥ ω_n^{-1/n}/n. Direct formalisation,
    from [menne_3_3_gamma_spec] and [menne2009_2_4]. *)
Corollary menne_3_3_gamma_properties (n : nat) : (0 < n)%N ->
  [/\ 0 < menne_3_3_gamma R n,
    forall m : nat, menne_3_3_isoperimetric_property n m (menne_3_3_gamma R n),
    forall gamma : R, (forall m : nat, menne_3_3_isoperimetric_property n m gamma) ->
      menne_3_3_gamma R n <= gamma &
    real_power (omega n) (- n%:R^-1) / n%:R <= menne_3_3_gamma R n].
Proof.
move=> n0.
have [gamma0 adm least] := menne_3_3_gamma_spec menne2009_2_4 n0.
by split=> //; exact: menne2009_2_4 n0 _ (adm 0%N).
Qed.

End Remark24.
