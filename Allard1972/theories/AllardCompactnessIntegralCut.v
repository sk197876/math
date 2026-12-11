(** Allard (1972), end of the proof of 6.4, pp. 458–459.
    On a compact cut with null boundary, the positive
    density gives rectifiability by 5.5(1). The good
    centres and 6.3 make the tangent multiplicities integers,
    and 3.5(1)(c) gives integrality of the cut. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricDensities MetricClosedBalls
  MetricSubsetBackground PartialFunctionUP MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalWeightRegularity
  AllardIntegralDensity AllardCompactnessStatement AllardCompactnessCentres
  AllardCompactnessCutRectifiable AllardCompactnessPointMultiplicity AllardMetricDensityRepresentation
  AllardRectifiableSeries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessIntegralCut.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation B := (@metric_closed_ball R X).
Variables (U K : set X) (M : R).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Local Notation mu v := (@local_varifold_weight R n k.+1 U v).
Local Notation eta v := (@allard_local_total_first_variation R n k.+1 U v).
Local Notation I := (@interior X K).
Local Notation cut := (@allard_local_base_cut R n k.+1 U V K).
Local Notation rho := (varifold_weight cut).

Theorem allard_6_4_compact_cut_integral :
  (k.+1 <= n)%N -> open U -> compact K -> K `<=` U -> 0 <= M ->
  (forall j, is_local_integral_varifold (V_ j)) -> allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (forall j, (mu (V_ j) K <= M%:E)%E) -> (forall j, (eta (V_ j) I <= M%:E)%E) ->
  (forall j C, compact C -> C `<=` U -> (eta (V_ j) C < +oo)%E) ->
  (forall C, compact C -> C `<=` U -> (eta V C < +oo)%E) ->
  mu V (K `\` I) = 0%E ->
  measure_almost_everywhere_on (mu V) U [set a : X | (1 <= lower_metric_density k.+1 (mu V) a)%E] ->
  is_integral_varifold cut.
Proof.
move=> dim open_U compact_K K_U M0 integral_V_ is_V weak mass_bound variations
  finite_V_ finite_V boundary_null lower.
have is_V_ j := (integral_V_ j).1.
have is_cut := allard_local_base_cut_varifold is_V compact_K K_U.
have measure_rho := (allard_3_1 is_cut).1.
have measure_mu := allard_local_weight_is_measure is_V.
have positive : measure_almost_everywhere_on (mu V) U
    [set a : X | (0 < upper_metric_density k.+1 (mu V) a)%E].
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono measure_mu _
    ((measure_almost_everywhere_on_implication _ _ _).1 lower))=> a lower_a Ua.
  apply: lt_le_trans _ (@metric_densities_ordered R X k.+1 (mu V) a).
  exact: lt_le_trans (ltac:(by rewrite lte_fin ltr01) : (0 < (1:R)%:E)%E) (lower_a Ua).
have [rectifiable pointwise] := @allard_6_4_compact_cut_rectifiable R n k U K V
  dim open_U compact_K K_U is_V finite_V boundary_null positive.
have centres := @allard_6_4_ratio_centres R n k.+1 U I K M V_ V
  open_U (@open_interior X K) compact_K K_U (@subset_refl X I) is_V_ is_V weak variations.
have good : measure_almost_everywhere_on rho I [set a : X | exists2 p : nat, (0 < p)%N &
    forall D, 0 < D -> B a (2*D) `<=` I -> forall N e, 0 < e ->
    exists i y, (N <= i)%N /\ mdist a y < e /\ B y D `<=` I /\
    forall r, 0 < r -> r < D -> (eta (V_ i) (B y r) <= p%:R%:E * mu (V_ i) (B y r))%E].
  rewrite /measure_almost_everywhere_on allard_local_base_cut_weight.
  rewrite setIidl; first exact: centres.
  by move=> x [inside _]; exact: (@interior_subset X K _ inside).
have good_here := (measure_almost_everywhere_on_implication _ _ _).1 good.
apply: (@allard_3_5_1_c_if R n k.+1 cut dim rectifiable).
apply: (measure_almost_everywhere_mono measure_rho _
  (measure_almost_everywhere_and measure_rho pointwise good_here))=> a
  [[d [T [C [Ia d0 density representation tangent]]]] centres_a].
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP a I).1
  (open_nbhs_nbhs (conj (@open_interior X K) Ia)).
pose D := e/3.
have D0 : 0 < D by rewrite /D divr_gt0 ?ltr0n.
have twice_small : 2*D < e.
  by rewrite /D mulrA ltr_pdivrMr ?ltr0n // (mulrC 2 e) (ltr_pM2l e0) ltr_nat.
have ball_in : B a (2*D) `<=` I.
  by move=> x close_x; apply: inside; exact: le_lt_trans close_x twice_small.
have [p _ selection] := centres_a Ia.
have [q [integer _]] := @allard_6_4_point_multiplicity R n k.+1 U I K a D M p V_ V T d C
  (andb_true_intro (conj (ltn0Sn k) dim)) open_U compact_K K_U (@subset_refl X I)
  D0 M0 integral_V_ is_V weak boundary_null mass_bound finite_V_
  (selection D D0 ball_in) d0 representation tangent.
exists q; rewrite -integer.
exact: (@allard_density_graph_inner_norm R n k.+1 a rho d%:E).2 density.
Qed.

End CompactnessIntegralCut.
