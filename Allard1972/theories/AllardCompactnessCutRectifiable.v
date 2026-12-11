(** Allard (1972), use of 5.5(1) in 6.4, p. 458.
    Localise to a neighbourhood of a compact cut whose
    boundary has zero mass. Transfer the positive-density
    plane and disintegration to that cut at its interior
    points. The cut is rectifiable and its tangent is flat. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities
  MetricClosedBalls MetricSubsetBackground PartialFunctionUP
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  PositiveRadiusEventualCongruence CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardVarifoldBlowup AllardVarifoldTangents AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalWeightRegularity AllardLocalVarifoldRestriction AllardRadialLocalVarifold
  AllardRectifiabilityPositive AllardRectifiableVarifolds AllardRectifiableDisintegration
  AllardDisintegration AllardTangentLocality AllardMetricDensityRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessCutRectifiable.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation GA := (projection_grassmann R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation KC := (@compactly_supported_continuous_functions R GA).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Variables (U K : set X).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k.+1 U V).
Local Notation mu := (varifold_weight ambient).
Local Notation eta := (@allard_local_total_first_variation R n k.+1 U V).
Local Notation cut := (@allard_local_base_cut R n k.+1 U V K).
Local Notation rho := (varifold_weight cut).
Local Notation I := (@interior X K).
Local Notation positive nu := [set a : X | (0 < upper_metric_density k.+1 nu a)%E].
Local Notation model d T := (fun A : set GB => (d%:E * @set_varifold R n k.+1 (F T) A)%E).

Theorem allard_6_4_compact_cut_rectifiable :
  (k.+1 <= n)%N -> open U -> compact K -> K `<=` U ->
  allard_local_varifold V ->
  (forall C : set X, compact C -> C `<=` U -> (eta C < +oo)%E) ->
  mu (K `\` I) = 0%E -> measure_almost_everywhere_on mu U (positive mu) ->
  is_rectifiable_varifold cut /\
  measure_almost_everywhere rho [set a : X | exists (d : R) (T : GA) (C : set GB -> \bar R),
    [ /\ I a, 0 < d, partial_function_graph (metric_density k.+1 rho) a d%:E,
      (forall A, C A = model d T A) & varifold_tangents cut a C ]].
Proof.
move=> dim open_U compact_K K_U is_V finite boundary_null positive_ae.
have is_cut := allard_local_base_cut_varifold is_V compact_K K_U.
have [measure_rho _] := allard_3_1 is_cut.
have measure_mu := allard_local_weight_is_measure is_V.
have I_K := @interior_subset X K.
have I_U := subset_trans I_K K_U.
have open_I := @open_interior X K.
have [W [G [is_W radon_delta domain equivalent _]]] :=
  allard_radial_local_varifold is_V open_U compact_K K_U finite.
have [open_G [K_G G_U]] := domain.
pose tau := varifold_weight W.
have measure_tau := (allard_3_1 is_W).1.
have cut_weight := @allard_local_base_cut_weight R n k.+1 U V K.
have rho_mu A : A `<=` I -> rho A = mu A.
  by move=> A_I; rewrite cut_weight (setIidl (subset_trans A_I I_K)).
have same A : A `<=` pi @^-1` I -> W A = cut A.
  move=> A_I.
  have A_K : A `<=` pi @^-1` K by move=> z Az; exact: I_K _ (A_I z Az).
  have A_G : A `<=` pi @^-1` G by move=> z Az; exact: K_G _ (A_K z Az).
  by rewrite (equivalent A A_G) (@allard_local_base_cut_agreement R n k.+1 U V K A A_K).
have weights A : A `<=` I -> tau A = rho A.
  by move=> A_I; rewrite /tau /rho /varifold_weight /measure_pushforward;
    apply: same=> z Az; exact: A_I.
have upper_same a : I a -> upper_metric_density k.+1 tau a = upper_metric_density k.+1 mu a.
  move=> Ia.
  have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP a I).1
    (open_nbhs_nbhs (conj open_I Ia)).
  have equal r : 0 < r < e -> metric_ball_density k.+1 tau a r = metric_ball_density k.+1 mu a r.
    move=> /andP [_ re].
    have B_I : metric_closed_ball a r `<=` I by move=> x xr; exact: inside x (le_lt_trans xr re).
    by rewrite /metric_ball_density (weights _ B_I) (rho_mu _ B_I).
  exact: (@positive_radius_limits_eventual_congr R _ _ e e0 equal).1.
have positive_tau : measure_almost_everywhere_on rho I (positive tau).
  rewrite /measure_almost_everywhere_on rho_mu; last exact: subDsetl.
  apply: (measure_null_subset measure_mu _ positive_ae)=> x [Ix not_pos].
  split; first exact: I_U x Ix.
  move=> pos; apply: not_pos.
  by change (is_true (0 < upper_metric_density k.+1 tau x)%E); rewrite upper_same.
pose good := [set a : X | exists (d : R) (T : GA), [ /\
  0 < d, partial_function_graph (metric_density k.+1 tau) a d%:E,
  partial_function_graph (@approximate_tangent_plane R n k.+1 tau) a T,
  (forall C, varifold_tangents W a C -> forall A, C A = model d T A) &
  forall beta, KC beta -> varifold_quotient W a beta r @[r --> 0^'+] --> beta T ]].
have good_ae := @allard_5_5_positive_density_stratum R n k W is_W radon_delta.
have cut_good : measure_almost_everywhere_on rho (I `&` positive tau) good.
  rewrite /measure_almost_everywhere_on -(weights _ _); last by move=> x [[Ix _] _].
  by apply: (measure_null_subset measure_tau _ good_ae)=> x [[_ pos] bad].
have interior_ae : measure_almost_everywhere rho I.
  by rewrite /measure_almost_everywhere cut_weight setIC.
have data_ae : measure_almost_everywhere rho [set x : X | I x /\ good x].
  have interprets1 := (measure_almost_everywhere_on_implication _ _ _).1 positive_tau.
  have interprets2 := (measure_almost_everywhere_on_implication _ _ _).1 cut_good.
  apply: (measure_almost_everywhere_mono measure_rho _
    (measure_almost_everywhere_and measure_rho interior_ae
      (measure_almost_everywhere_and measure_rho interprets1 interprets2)))=> x [Ix [pos data]].
  by split; [exact: Ix|exact: data (conj Ix (pos Ix))].
have pointwise : measure_almost_everywhere rho [set x : X |
    exists (d : R) (T : GA) (C : set GB -> \bar R), [ /\
      I x, 0 < d, partial_function_graph (metric_density k.+1 rho) x d%:E,
      (partial_function_graph (@approximate_tangent_plane R n k.+1 rho) x T /\
        forall beta, KC beta -> varifold_quotient cut x beta r @[r --> 0^'+] --> beta T) &
      (forall A, C A = model d T A) /\ varifold_tangents cut x C ]].
  apply: (measure_almost_everywhere_mono measure_rho _ data_ae)=> x
    [Ix [d [T [d0 density tangent_plane all_tangents quotient]]]].
  have upper : (upper_metric_density k.+1 tau x < +oo)%E.
    by rewrite ((@metric_density_graph R X k.+1 tau x d%:E).1 density).1 ltry.
  have [_ [C tangent]] := @allard_3_4_1 R n k.+1 W x is_W upper.
  have tangent_cut := @allard_tangent_locality R n k.+1 W cut I x
    is_W is_cut open_I Ix same C tangent.
  have density_cut := (@allard_density_local_agreement R X k.+1 tau rho I x
    open_I Ix weights d%:E).1 density.
  have plane_cut := (@allard_approximate_plane_locality R n k.+1 W cut I x
    open_I Ix same T).1 tangent_plane.
  have quotient_cut beta : KC beta -> varifold_quotient cut x beta r @[r --> 0^'+] --> beta T.
    move=> compact_beta.
    have equal := @allard_disintegration_quotient_locality R n k.+1 W cut I x
      is_W is_cut open_I Ix same beta compact_beta.
    exact: (cvg_trans (near_eq_cvg equal) (quotient beta compact_beta)).
  by exists d, T, C; split=> //; split; first exact: all_tangents.
split.
- apply: (@allard_3_5_1_a_if R n k.+1 cut dim is_cut).
  apply: (measure_almost_everywhere_mono measure_rho _ pointwise)=> x
    [d [T [C [_ d0 density [plane quotient] _]]]].
  split; last by exists T.
  by exists d; split.
- apply: (measure_almost_everywhere_mono measure_rho _ pointwise)=> x
    [d [T [C [Ix d0 density _ [eq_C tangent_C]]]]].
  by exists d, T, C; split.
Qed.

End CompactnessCutRectifiable.
