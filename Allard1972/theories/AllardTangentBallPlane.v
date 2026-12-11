(** Allard (1972), use of 5.3 in the proof of 5.5(1),
    p. 451. On each centred ball, a stationary tangent
    of normalised mass d has a plane restriction when its
    lower density is at least d almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities
  MetricClosedBalls CoveringFamilyUP MetricSubsetBackground EuclideanBallVolume
  PartialFunctionUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureSupportUP MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalVarifoldOpenRestriction AllardWholeSpaceVarifold
  AllardMonotonicityLemma AllardSetVarifold AllardStationaryPlaneTheorem AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentBallPlane.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc U := (set_val : L U -> GB).
Variable W : set GB -> \bar R.
Variables (r d : R).
Local Notation U := (@metric_open_ball R X (0 : X) r).
Local Notation mu := (varifold_weight W).
Local Notation local := (@allard_local_open_restrict R n k setT U
  (@allard_whole_space_varifold R n k W)).
Local Notation mu_U := (@local_varifold_weight R n k U local).

Theorem allard_5_5_tangent_plane_on_ball :
  (0 < k)%N -> 0 < r -> 0 < d -> is_varifold W -> is_stationary_first_variation W ->
  mu U = (d*alpha*r^+k)%:E -> measure_support mu (0:X) ->
  measure_almost_everywhere_on mu U [set x : X | (d%:E <= lower_metric_density k mu x)%E] ->
  exists (T : GA) (c : R), [ /\ 0 < c,
    partial_function_graph (metric_density k mu_U) 0 c%:E &
    forall A : set GB, A `<=` pi @^-1` U ->
      W A = (c%:E * @set_varifold R n k (F T `&` U) A)%E].
Proof.
move=> k0 r0 d0 is_W stationary mass_U support_0 lower.
have [measure_mu _] := allard_3_1 is_W.
have origin_U : U (0:X) by change (mdist (0:X) (0:X) < r); rewrite mdistxx.
have open_U := @metric_open_ball_open R X 0 r.
have is_full := allard_whole_space_varifold_radon is_W.
have is_local := @allard_local_open_restrict_varifold R n k setT U (@subsetT X U) open_U _ is_full.
have eq_weight : mu_U = measure_restrict mu U.
  apply: funext=> B; rewrite /measure_restrict -setIC.
  by rewrite allard_local_open_restrict_weight /local_varifold_weight
    allard_whole_space_varifold_ambient.
have stationary_U : (@allard_local_total_first_variation R n k U local) U = 0%E.
  have zero := (stationary_total_first_variation is_W).1 stationary.
  have mono := measure_mono (total_first_variation_is_measure is_W) (subsetT U).
  have zero_U : total_first_variation W U = 0%E.
    apply/le_anti/andP; split; last exact: total_first_variation_ge0.
    by move: mono; rewrite /is_stationary_in in zero; rewrite zero.
  rewrite (@allard_local_open_restrict_variation R n k setT U (@subsetT X U) open_U
    _ U is_full (@subset_refl X U)).
  by rewrite (allard_whole_space_variation_open is_W open_U).
have support_U : measure_support mu_U (0:X).
  apply/(measure_support_neighborhood_law (measure_support_specification mu_U) (0:X)).
  move=> G open_G origin_G.
  rewrite eq_weight /measure_restrict.
  exact: (measure_support_neighborhood_law (measure_support_specification mu) (0:X)).1
    support_0 _ (openI open_U open_G) (conj origin_U origin_G).
have good x : U x -> (d%:E <= lower_metric_density k mu x)%E ->
  exists c : R, partial_function_graph (metric_density k mu_U) x c%:E /\
    (mu_U U <= (c*alpha*r^+k)%:E)%E.
  move=> Ux density_x.
  have [s s0 small] := (metricType_numDomainType.nbhs_mdistP x U).1
    (open_nbhs_nbhs (conj open_U Ux)).
  have radius0 : 0 < s/2 by rewrite divr_gt0.
  have ball_U : metric_closed_ball x (s/2) `<=` U.
    move=> y near; apply: small.
    apply: le_lt_trans near _.
    rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n; lra.
  have [_ [c [density _]]] := @allard_5_1_2_monotonicity R n k U local x (s/2)
    open_U is_local stationary_U radius0 ball_U.
  have density_amb := (@allard_local_open_restrict_density R n k setT U open_U _ x c%:E Ux).1 density.
  change (partial_function_graph (metric_density k
    (varifold_weight (allard_local_to_ambient (allard_whole_space_varifold W)))) x c%:E) in density_amb.
  rewrite allard_whole_space_varifold_ambient in density_amb.
  have lower_eq := (metric_density_graph _ _ _ _).1 density_amb.
  rewrite lower_eq.2 lee_fin in density_x.
  exists c; split=> //.
  rewrite eq_weight /measure_restrict setIid mass_U lee_fin.
  rewrite -!mulrA.
  have alpha0 := (euclidean_unit_ball_volumeE R k).2.
  exact (@ler_wpM2r R (alpha*r^+k) (mulr_ge0 (ltW alpha0) (exprn_ge0 _ (ltW r0))) d c density_x).
have good_ae : measure_almost_everywhere_on mu_U U [set x : X | exists c : R,
    partial_function_graph (metric_density k mu_U) x c%:E /\
    (mu_U U <= (c*alpha*r^+k)%:E)%E].
  have imag : measure_almost_everywhere_on mu U [set x : X | exists c : R,
      partial_function_graph (metric_density k mu_U) x c%:E /\
      (mu_U U <= (c*alpha*r^+k)%:E)%E].
    apply/measure_almost_everywhere_on_implication.
    apply: (measure_almost_everywhere_mono measure_mu _
      ((measure_almost_everywhere_on_implication _ _ _).1 lower))=> x near_good Ux.
    exact: good Ux (near_good Ux).
  have equal (A : set X) : U `&` (U `\` A) = U `\` A.
    by apply/seteqP; split=> x; [case | move=> hx; split; [exact: hx.1 | exact: hx]].
  rewrite {1}eq_weight /measure_almost_everywhere_on /measure_restrict equal.
  exact: imag.
have [T [c [c0 density representation]]] :=
  @allard_5_3 R n k r local k0 r0 is_local stationary_U support_U good_ae.
exists T, c; split=> // A A_U.
pose B := (inc U) @^-1` A.
have image : (inc U) @` B = A.
  apply/seteqP; split.
  - by move=> z [w Aw <-].
  - by move=> z Az; exists (exist _ z (mem_set (A_U z Az))).
have source : local B = W A.
  by rewrite /local /allard_local_open_restrict image allard_whole_space_varifold_ambient.
by rewrite -source representation image.
Qed.

End TangentBallPlane.
