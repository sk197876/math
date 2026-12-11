(** Federer (1969), 4.2.15, pp. 411–413: restrictions of a normal
    cycle to closed balls B(a,r) and their boundaries.  For
    u(x) = |x - a| and a normal current T with boundary T = 0 the
    boundary of T restricted to B(a,r) = {x : u(x) <= r} is the slice
    <T,u,r+> of 4.2.1, p. 395, for every r; hence it is normal for
    almost every r, and its mass is bounded by the lower derivative of
    r mapped to ||T|| B(a,r).  These are the uses of 4.2.1 on p. 411,
    last line, and p. 412, lines 1–4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerNormDifferential HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentDomain CurrentSpaces CurrentBoundary NormalisedCurrentSealed
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentMassFiniteAlgebra CurrentMassZeroDetection NormalCurrentsUP
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSupportGeometry MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity LebesgueScalarMeasure
  CurrentSliceCompletion PositiveRadiusLimits CurrentSliceMass
  CurrentIntegrationCriterion DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP SmoothCompactSet
  IntegralCurrentClassesUP
  ExtendedRealBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BallDistance.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).

(** Source for [ball_distance]: the function u(x) = |x - a| of
    Federer 4.2.15, p. 412, line 1. *)
Definition ball_distance (a x : X) : R := NX (x - a).

(** Source for [ball_distance_lipschitz_bound]: Lip(u) <= 1 for
    u(x) = |x - a|, used with 4.2.1 in Federer 4.2.15, p. 412. *)
Lemma ball_distance_lipschitz_bound a :
  @is_metric_lipschitz_bound R XT (real_line_metric R) setT
    (ball_distance a) 1.
Proof.
split; first exact: ler01.
move=> x y _ _; rewrite real_line_metric_distanceE real_norm_metric_distanceE.
rewrite mul1r /ball_distance.
have -> : x - y = (x - a) - (y - a) by rewrite opprB addrA subrK.
exact: inner_norm_reverse_triangle.
Qed.

(** Source for [ball_distance_lipschitz]: u is Lipschitzian,
    Federer 4.2.15, p. 412. *)
Lemma ball_distance_lipschitz a :
  @is_metric_lipschitz R XT (real_line_metric R) setT (ball_distance a).
Proof.
by exists 1; split; [exact: ltr01 | exact: ball_distance_lipschitz_bound].
Qed.

(** Source for [ball_distance_lipschitz_constant]: the least
    Lipschitz constant of u is at most 1, Federer 4.2.15, p. 412. *)
Lemma ball_distance_lipschitz_constant a :
  metric_lipschitz_constant (ball_distance_lipschitz a) <= 1.
Proof.
exact: (least_metric_lipschitz_minimal
  (metric_lipschitz_constant_specification (ball_distance_lipschitz a))
  (ball_distance_lipschitz_bound a)).
Qed.

(** Source for [ball_distance_continuous]: continuity of u,
    needed for the slices of Federer 4.2.1, p. 395. *)
Lemma ball_distance_continuous a :
  continuous (ball_distance a : XT -> real_line_metric R).
Proof.
exact: (metric_local_lipschitz_continuous_whole
  (metric_lipschitz_is_local (ball_distance_lipschitz a))).
Qed.
End BallDistance.

Section MeasurableRestrictionZero.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU k).

(** Source for [measurable_restriction_variation_measure]: the
    variation of a represented current is a measure, Federer 4.1.5,
    p. 351, and 4.1.7, p. 356. *)
Lemma measurable_restriction_variation_measure (S : C)
    (hS : @is_integration_representable_current R h2 n k U hU S) :
  is_measure (@NormalisedCurrent.measure R h2 n k U hU S hS).
Proof.
exact: (distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n k U hU S hS))).
Qed.

(** Source for [measurable_restriction_variation_le_mass]: the
    inequality ||S||(A) <= M(S), Federer 4.1.7, p. 358. *)
Lemma measurable_restriction_variation_le_mass (S : C)
    (hS : @is_integration_representable_current R h2 n k U hU S)
    (A : set UT) :
  (@NormalisedCurrent.measure R h2 n k U hU S hS A <=
    @CurrentMass.value R h2 n k U hU S)%E.
Proof.
rewrite (@current_represented_mass_total R h2 n k U hU S hS).
exact: measure_mono (measurable_restriction_variation_measure hS) _ _
  (subsetT A).
Qed.

(** Source for [measurable_restriction_zero_current]: the
    restriction of the zero current to a measurable set vanishes,
    Federer 4.1.7, p. 356, used for (boundary T) restricted to
    B(a,r) when boundary T = 0 in 4.2.15, p. 411. *)
Lemma measurable_restriction_zero_current (S : C)
    (hS : @is_integration_representable_current R h2 n k U hU S)
    (A : set UT)
    (hA : measure_measurable
      (@NormalisedCurrent.measure R h2 n k U hU S hS) A) :
  S = 0 -> @current_measurable_restriction R h2 n k U hU S hS A hA = 0.
Proof.
move=> hZero; apply: current_mass_zero_implies_zero.
rewrite current_measurable_restriction_mass.
apply/eqP; rewrite eq_le; apply/andP; split; last first.
  exact: measure_nonnegative (measurable_restriction_variation_measure hS) A.
apply: (le_trans (measurable_restriction_variation_le_mass hS A)).
by rewrite hZero current_mass_zero.
Qed.
End MeasurableRestrictionZero.

Section BallRestriction.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation UT := (current_domain R n Full).

(** Source for [ball_restriction]: the current T restricted to the
    closed ball B(a,r) = {x : |x - a| <= r}, Federer 4.2.15,
    pp. 411–413, written as the restriction to the closed sublevel
    set of u(x) = |x - a| in 4.2.1, p. 395. *)
Definition ball_restriction k (T : C k)
    (hT : @is_integration_representable_current R h2 n k Full hFull T)
    (a : X) (r : R) : C k :=
  @current_measurable_restriction R h2 n k Full hFull T hT
    (@current_slice_closed_sublevel R n Full (ball_distance a) r)
    (@current_slice_closed_sublevel_measurable R h2 n Full hFull
      (ball_distance a) (ball_distance_continuous (a:=a)) k T hT r).

(** Source for [has_rectifiable_ball_boundaries]: the hypothesis of
    Federer 4.2.15, p. 411: for each a in R^n, the boundary of T
    restricted to B(a,r) belongs to R_(m-1)(R^n) for L^1 almost all
    positive numbers r.  Here m = k + 1. *)
Definition has_rectifiable_ball_boundaries k (T : C k.+1)
    (hT : @is_integration_representable_current R h2 n k.+1 Full hFull T) :
    Prop :=
  forall a : X, measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set r | 0 < r -> @is_rectifiable_current R h2 n Full hFull k
      (@current_boundary R h2 n k Full hFull (ball_restriction hT a r))].

Section NormalCycle.
Variable k : nat.
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : @current_boundary R h2 n k Full hFull T = 0.
Variable a : X.
Local Notation hT := hNormal.1.1.
Local Notation hBT := hNormal.1.2.
Local Notation u := (ball_distance a).
Local Notation hu := (ball_distance_continuous (a:=a)).
Local Notation slice := (@current_slice_plus R h2 n k Full hFull u hu T hT hBT).

(** Source for [ball_restriction_boundary_slice]: since boundary
    T = 0, the boundary of T restricted to B(a,r) is the slice
    <T,u,r+> for every r, Federer 4.2.15, p. 411, last line, by the
    second form of the slice in 4.2.1, p. 395. *)
Lemma ball_restriction_boundary_slice r :
  @current_boundary R h2 n k Full hFull (ball_restriction hT a r) =
  slice r.
Proof.
rewrite current_slice_plus_closed_sublevel_form.
by rewrite [X in _ - X]measurable_restriction_zero_current // subr0.
Qed.

(** Source for [ball_restriction_support]: the support of T
    restricted to B(a,r) lies in spt T, Federer 4.1.7, p. 356. *)
Lemma ball_restriction_support r :
  @current_support R h2 n Full hFull k.+1 (ball_restriction hT a r) `<=`
  @current_support R h2 n Full hFull k.+1 T.
Proof. exact: current_measurable_restriction_support_subset. Qed.

(** Source for [support_index]: the compact support of a normal
    current as an index K of Federer 4.1.1, p. 343. *)
Definition normal_support_index : smooth_compact_set hNX Full :=
  @Build_smooth_compact_set R X NX hNX Full
    (@current_support R h2 n Full hFull k.+1 T) (fun _ _ => Logic.I)
    hNormal.2.

(** Source for [ball_restriction_normal_of_slice]: if the slice
    <T,u,r+> is normal, then T restricted to B(a,r) is normal,
    Federer 4.2.15, p. 411, via 4.2.1, p. 395. *)
Lemma ball_restriction_normal_of_slice r :
  @is_normal_current R h2 n Full hFull k (slice r) ->
  @is_normal_current R h2 n Full hFull k.+1 (ball_restriction hT a r).
Proof.
move=> hSlice; split; first split.
- exact: current_measurable_restriction_representable.
- by rewrite /= ball_restriction_boundary_slice; exact: hSlice.1.1.
- apply: (@current_support_compact_bound R h2 n k.+1 Full hFull
    normal_support_index).
  exact: ball_restriction_support.
Qed.

(** Source for [ball_restriction_normal_ae]: for L^1 almost all r,
    T restricted to B(a,r) is normal and so is its boundary,
    Federer 4.2.15, p. 411, by 4.2.1, p. 395. *)
Lemma ball_restriction_normal_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set r |
    @is_normal_current R h2 n Full hFull k.+1 (ball_restriction hT a r) /\
    @is_normal_current R h2 n Full hFull k
      (@current_boundary R h2 n k Full hFull (ball_restriction hT a r))].
Proof.
have hAe := @current_slice_plus_normal_ae R h2 n k Full hFull u
  (ball_distance_lipschitz a) T hNormal.
apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R) _ hAe).
move=> r /= hr.
have hSlice : @is_normal_current R h2 n Full hFull k (slice r).
  by have -> : hu = metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local (ball_distance_lipschitz a))
    by exact: Prop_irrelevance.
split; first exact: ball_restriction_normal_of_slice.
by rewrite ball_restriction_boundary_slice.
Qed.
End NormalCycle.
End BallRestriction.

Section BallMass.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).

(** Source for [extended_scale_le_one]: L x <= x for 0 <= L <= 1 and
    0 <= x <= +oo, a scalar step in Federer 4.2.15, p. 412. *)
Lemma extended_scale_le_one (L : R) (x : \bar R) :
  0 <= L -> L <= 1 -> (0 <= x)%E -> (L%:E * x <= x)%E.
Proof.
move=> hL0 hL1; case: x => [x| |] hx.
- rewrite -EFinM lee_fin; rewrite lee_fin in hx; exact: ler_piMl.
- exact: leey.
- by rewrite leeNy_eq in hx.
Qed.

Variable k : nat.
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : @current_boundary R h2 n k Full hFull T = 0.
Variable a : X.
Local Notation hT := hNormal.1.1.
Local Notation u := (ball_distance a).
Local Notation muT := (@NormalisedCurrent.measure R h2 n k.+1 Full hFull T hT).

(** Source for [ball_restriction_boundary_mass]: the mass estimate
    M(boundary [T restricted to B(a,r)]) = M<T,u,r+> <= lower
    derivative of ||T|| B(a,.) at r, Federer 4.2.15, p. 412,
    lines 1–4, from 4.2.1, p. 395, with Lip(u) <= 1.  The band is
    {x : r < u(x) < r + h}. *)
Lemma ball_restriction_boundary_mass r :
  (@CurrentMass.value R h2 n k Full hFull
    (@current_boundary R h2 n k Full hFull (ball_restriction hT a r)) <=
  positive_radius_lower_limit
    (fun h : R => (muT (@current_slice_band R n Full u r h) / h%:E)%E))%E.
Proof.
rewrite (ball_restriction_boundary_slice hNormal hCycle).
have hBound := @current_slice_mass_liminf R h2 n k Full hFull u
  (ball_distance_lipschitz a) T hNormal r.
have -> : ball_distance_continuous (a:=a) =
  metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local (ball_distance_lipschitz a))
  by exact: Prop_irrelevance.
apply: (le_trans hBound); apply: extended_scale_le_one.
- exact: (least_metric_lipschitz_bound
    (metric_lipschitz_constant_specification (ball_distance_lipschitz a))).1.
- exact: ball_distance_lipschitz_constant.
- apply: (le_trans _ (positive_radius_lower_ge_level _ ltr01)).
  apply: extended_real_inf_greatest => y [h [/andP [hh _] ->]].
  apply: mule_ge0; first exact: measure_nonnegative
    (measurable_restriction_variation_measure hT) _.
  by rewrite inve_ge0 lee_fin ltW.
Qed.
End BallMass.
