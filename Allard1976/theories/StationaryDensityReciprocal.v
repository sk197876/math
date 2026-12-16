(** Allard and Almgren (1976), proof of 3(2)--(4), p. 90.
    The reciprocal density is a measurable scalar weight,
    bounded by one on the support. Its values off the support
    may be set using the positive truncation of the density. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric CoveringFamilyUP
  MetricSubsetBackground MetricDensities MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP TopologicalBorel ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionPreimages MeasurableFunctionUP MeasurableGraphEquivalence MeasurableExtendedRationalRays
  SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardMonotonicityDensity.
From Allard1976 Require Import StationaryLocalDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryDensityReciprocal.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Variable U : set X.
Local Notation Loc := (@metric_subset R GB (pi @^-1` U)).
Variable V : set Loc -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation eta := (@allard_local_total_first_variation R n 1 U V).
Local Notation B a r := (@metric_open_ball R X a r).
Local Notation supp := (measure_support mu).
Local Notation actual a c := (partial_function_graph (metric_density 1 mu) a c%:E).

Theorem allard_almgren_3_stationary_reciprocal_density :
  open U -> @is_local_integral_varifold R n 1 U V -> eta U=0%E ->
  exists theta : X -> R,
    (forall x, 1 <= theta x) /\
    (forall x, U x -> supp x -> actual x (theta x)) /\
    (forall x, U x -> supp x -> exists D, 0 < D /\
      forall r, 0 < r < D -> ((theta x*(2*r))%:E <= mu (B x r))%E) /\
    (forall x t, U x -> theta x < t -> exists d, 0 < d /\
      forall z, B x d z -> U z /\ theta z < t) /\
    forall rho : set X -> \bar R, is_measure rho -> is_borel_regular_measure rho ->
      is_measure_measurable_function rho (real_total_integrand (fun x => (theta x)^-1)).
Proof.
move=> open_U integral_V stationary.
have is_V := integral_V.1.
have exists_c x : exists c : R, U x -> actual x c.
  case: (pselect (U x))=> [Ux|outside]; last by exists 0; move=> Ux; exact: False_rect _ (outside Ux).
  have [c [D [value _]]] := @allard_almgren_3_local_density_lower_ball R n U V x open_U is_V stationary Ux.
  by exists c.
have [c h_c] := choice exists_c.
pose theta x := if pselect (U x) then Num.max 1 (c x) else (1:R).
have theta_on x : U x -> theta x=Num.max 1 (c x).
  by move=> Ux; rewrite /theta; case: (pselect (U x)).
have theta_off x : ~U x -> theta x = (1:R).
  by move=> nUx; rewrite /theta; case: (pselect (U x)).
have lower_one x : 1 <= theta x.
  case: (pselect (U x))=> [inside|outside].
  - by rewrite (theta_on x inside) le_max lexx.
  by rewrite (theta_off x outside) lexx.
have actual_support x : U x -> supp x -> actual x (theta x).
  move=> Ux support_x.
  have value := h_c x Ux.
  have theta_ge := @allard_almgren_3_local_density_at_least_one_on_support R n U V x (c x)
    open_U integral_V stationary Ux support_x value.
  by rewrite (theta_on x Ux) (max_r theta_ge).
have lower_support x : U x -> supp x -> exists D, 0 < D /\
    forall r, 0 < r < D -> ((theta x*(2*r))%:E <= mu (B x r))%E.
  move=> Ux support_x.
  have [c' [D [at_c' [D0 bound]]]] := @allard_almgren_3_local_density_lower_ball R n U V x open_U is_V stationary Ux.
  have same := EFin_inj (partial_function_single_valued (actual_support x Ux support_x) at_c').
  by exists D; rewrite same.
have upper x t : U x -> theta x < t -> exists d, 0 < d /\ forall z, B x d z -> U z /\ theta z < t.
  move=> Ux below.
  have one_t := le_lt_trans (lower_one x) below.
  have c_t : c x < t.
    by move: below; rewrite (theta_on x Ux) gt_max one_t.
  have [d d0 around] := @allard_5_1_2_upper_semicontinuous R n 1 U V x (c x) t
    open_U is_V stationary Ux (h_c x Ux) c_t.
  exists d; split; first exact d0.
  move=> z near; have [Uz [b at_b bt]] := around z near.
  split; first exact Uz.
  have eq_value := EFin_inj (partial_function_single_valued (h_c z Uz) at_b).
  by rewrite (theta_on z Uz) eq_value gt_max one_t bt.
exists theta; split; first exact lower_one.
split; first exact actual_support.
split; first exact lower_support.
split; first exact upper.
move=> rho rho_measure rho_regular.
have ray t : measure_measurable rho [set x : X | theta x < t].
  case: (ltP 1 t)=> one_t; last first.
  have empty : [set x : X | theta x < t] = set0.
    by apply/seteqP; split=> x; [move=> hx; have := lt_le_trans (le_lt_trans (lower_one x) hx) one_t; rewrite ltxx|case].
  by rewrite empty; exact: measure_measurable_empty rho_measure.
  pose O := [set x : X | U x /\ theta x < t].
  have O_open : open O.
    rewrite openE=> x [Ux below].
    have [d [d0 inside]] := upper x t Ux below.
    apply/(metricType_numDomainType.nbhs_mdistP x O).
    by exists d.
  have all : [set x : X | theta x<t] = O `|` (~` U).
    apply/seteqP; split=> x.
    + by move=> hx; case: (pselect (U x))=> [Ux|outside]; [left; split|right].
    move=> [[_ hx]|outside]; first exact hx.
    by rewrite /mkset /= (theta_off x outside).
  rewrite all; apply: (measure_measurable_union rho_measure).
  - exact: (borel_regular_borel_measurable rho_measure rho_regular (open_borel_set O_open)).
  exact: (borel_regular_borel_measurable rho_measure rho_regular (closed_borel_set (open_closedC open_U))).
pose reciprocal (x : X) : extended_real_line R := ((theta x)^-1)%:E.
have defined : measure_almost_everywhere rho (partial_function_domain (partial_function_total reciprocal)).
  by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true rho_measure.
have measured : is_measure_measurable_function rho (partial_function_total reciprocal).
  apply: (proj2 (@measurable_extended_rational_upper_rays_iff R X rho rho_measure (partial_function_total reciprocal) defined)).
  move=> q; rewrite partial_function_total_preimage.
  case: (ltP 0 (ratr q : R))=> q0.
  - have inv_q0 : 0 < (ratr q : R)^-1 by rewrite invr_gt0.
    have threshold x : ((ratr q : R) < (theta x)^-1) = (theta x < (ratr q : R)^-1).
      have theta0 := lt_le_trans ltr01 (lower_one x).
      by rewrite -{1}(invrK (ratr q : R)) (@ltf_pV2 R ((ratr q : R)^-1) (theta x) inv_q0 theta0).
    have law : reciprocal @^-1` [set y : extended_real_line R | ((ratr q : R)%:E < y)%E] =
      [set x | theta x < (ratr q : R)^-1].
      by apply/seteqP; split=> x; rewrite /reciprocal /preimage /mkset /= lte_fin threshold.
    by rewrite law; exact: ray.
  have all : reciprocal @^-1` [set y : extended_real_line R | ((ratr q : R)%:E < y)%E] = setT.
    apply/seteqP; split=> x // _.
    rewrite /reciprocal /preimage /mkset /= lte_fin.
    apply: le_lt_trans q0 _.
    by rewrite invr_gt0; exact: lt_le_trans ltr01 (lower_one x).
  by rewrite all; exact: measure_measurable_whole rho_measure.
apply: (@measurable_function_graph_equivalent R X _ rho (partial_function_total reciprocal)); last exact measured.
by move=> x a; rewrite real_total_integrand_graph.
Qed.

End StationaryDensityReciprocal.
