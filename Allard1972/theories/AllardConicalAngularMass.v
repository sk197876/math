(** Allard (1972), proof of 5.2(2)(b), p. 447.
    A smooth angular cut of the stationary varifold has
    constant normalised mass on centred closed balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricClosedBalls CoveringFamilyUP
  MetricSubsetBackground MetricDensities EuclideanBallVolume
  RealMetricBackground RealNormUP NormRegularity PartialFunctionUP
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureAlmostUP RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalFiniteAmbient AllardLocalWeightRegularity
  AllardStationaryBallEquality AllardStationaryRadialTangency
  AllardRadialCumulativeMeasures AllardRadialCumulativeFiniteness
  AllardRadialCumulativeTest AllardConicalAngularCut
  AllardConicalAngularRadialTest AllardConicalRadialMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalAngularMass.
Variables (R : realType) (n k : nat) (b : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation U := (@metric_open_ball R X (0 : X) b).
Local Notation A := (U `\` [set (0 : X)]).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation nu := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation C r := (@metric_closed_ball R X (0 : X) r).
Variable f : X -> R^o.
Local Notation cone := (A `&` [set x : X | 0 < f x]).
Local Notation W := (measure_restrict ambient (pi @^-1` cone)).
Local Notation beta := (allard_radial_mass_measure W).
Local Notation mass := (@allard_closed_ray_cumulative R beta).

Theorem allard_5_2_2_angular_mass_scale (c t lambda : R) :
  (0 < k)%N -> 0 < b ->
  allard_local_varifold V -> nu U = 0%E ->
  partial_function_graph (metric_density k mu) 0 c%:E ->
  (mu U <= (c*alpha*b^+k)%:E)%E ->
  norm_class_all_orders hN hAbs A f ->
  (forall x u, A x -> 0 < u -> A (u *: x) -> f (u *: x) = f x) ->
  0 < t < b -> 0 < lambda < 1 ->
  mu (C (lambda*t) `&` cone) = ((lambda^+k)%:E * mu (C t `&` cone))%E.
Proof.
move=> k0 b0 is_V stationary density bound smooth_f homogeneous
  /andP [t0 tb] /andP [lambda0 lambda1].
have open_U := @metric_open_ball_open R X 0 b.
have measure_mu := allard_local_weight_is_measure is_V.
have finite_V : (V setT < +oo)%E.
  have equal : mu U = V setT.
    rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
    congr V; by apply/seteqP; split=> // x _; exact: set_valP.
  by rewrite -equal; exact: le_lt_trans bound (ltry _).
have is_W := @allard_5_2_2_angular_cut_varifold R n k U V f open_U is_V finite_V smooth_f.
have radial := @allard_5_2_2_radial_tangency R n k U V (0:X) b c
  open_U is_V stationary b0 (@subset_refl X U) density bound.
have tangent : measure_almost_everywhere_on ambient (pi @^-1` U)
    [set z : GB | (set_val z.2 : Hom E E) z.1 = z.1].
  have equal : [set z : GB | (set_val z.2 : Hom E E) (z.1-0) = z.1-0] =
      [set z : GB | (set_val z.2 : Hom E E) z.1 = z.1].
    by apply: funext=> z; rewrite /= subr0.
  by rewrite -equal.
have [[measure_beta radon_beta] _] := allard_radial_cumulative_measures_radon is_W.
have negative_null := @allard_radius_image_negative_null R GB W
  (@allard_bundle_radius R n k) (varifold_measure is_W)
  (fun z => inner_norm_nonnegative IP z.1).
have mass_C r : beta [set s : S | s <= r] = mu (C r `&` cone).
  have [eq_weight _] := @allard_radial_cumulative_measuresE R n k W r.
  rewrite eq_weight /varifold_weight /measure_pushforward /measure_restrict.
  by rewrite preimage_setI setIC.
have finite_C r : 0 < r < b -> mu (C r) \is a fin_num.
  move=> /andP [r0 rb]; rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  have sub : C r `<=` U by move=> x hx; exact: le_lt_trans hx rb.
  exact: le_lt_trans (le_trans (measure_mono measure_mu sub) bound) (ltry _).
pose M := 1 + `|c*alpha|.
have M0 : 0 < M.
  apply: lt_le_trans ltr01 _.
  by rewrite /M lerDl normr_ge0.
have mass_bound r : 0 < r < b -> mass r <= M*r^+k.
  move=> range; have [r0 rb] := andP range.
  have ratio := @allard_5_2_2_radial_mass_constant R n k U V (0:X) b c
    open_U is_V stationary b0 (@subset_refl X U) density bound r range.
  have pow_nonzero : r^+k != 0 by rewrite gt_eqF ?exprn_gt0.
  have equal : fine (mu (C r)) = c*alpha*r^+k.
    by rewrite -ratio mulrAC mulVf ?mul1r.
  have sub := measure_mono measure_mu (@subIsetl X (C r) cone).
  rewrite /mass /allard_closed_ray_cumulative mass_C.
  have finite_cut : mu (C r `&` cone) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    have finite_r := finite_C r range.
    by apply: le_lt_trans sub _; move: finite_r;
      rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  have small := fine_le finite_cut (finite_C r range) sub.
  rewrite equal in small.
  have bound_c : c*alpha <= M.
    apply: le_trans (ler_norm _) _.
    by rewrite /M lerDr ler01.
  exact: le_trans small (ler_wpM2r (exprn_ge0 k (ltW r0)) bound_c).
have lambda_t : 0 < lambda*t < b.
  apply/andP; split; first by rewrite mulr_gt0.
  have smaller : lambda*t < t by rewrite -{2}(mul1r t) ltr_pM2r.
  exact: lt_trans smaller tb.
have same := @allard_5_2_2_radial_mass_constant_on_interval R k b M beta
  k0 b0 M0 measure_beta radon_beta negative_null mass_bound
  (fun theta derivative => @allard_5_2_2_angular_radial_test R n k b V f
    theta derivative is_V finite_V stationary smooth_f homogeneous tangent)
  (lambda*t) t lambda_t (andb_true_intro (conj t0 tb)).
have value r := (allard_radial_cumulative_finite measure_beta radon_beta negative_null r).1.
have real_compare : mass (lambda*t) = lambda^+k * mass t.
  have lambda_ne : lambda^+k != 0 by rewrite gt_eqF ?exprn_gt0.
  have t_ne : t^+k != 0 by rewrite gt_eqF ?exprn_gt0.
  have same_scale : ((lambda*t)^+k)^-1 * (lambda^+k * mass t) = (t^+k)^-1 * mass t.
    by rewrite exprMn invfM mulrACA mulVf // mul1r.
  apply: (mulfI (_ : ((lambda*t)^+k)^-1 != 0)).
  - by rewrite invr_eq0 exprMn mulf_eq0 (negPf lambda_ne) (negPf t_ne).
  - exact: eq_trans same (esym same_scale).
rewrite -(mass_C (lambda*t)) -(mass_C t) (value (lambda*t)) (value t).
change ((mass (lambda*t))%:E = ((lambda^+k)%:E * (mass t)%:E)%E).
by rewrite -EFinM real_compare.
Qed.

End ConicalAngularMass.
