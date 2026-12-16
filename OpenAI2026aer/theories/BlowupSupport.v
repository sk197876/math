(** OpenAI (2026), proof of Theorem 1.1, and blueprint ce:new-typical.
    The support of each tangent varifold lies in the approximate tangent
    cone. The argument for directions in a plane in Allard (1972), 5.5(1),
    p. 451, applies to each point of the support of an arbitrary tangent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities MetricDensityZero
  MetricDensityZeroPowerMass MetricDensityNumericalBounds MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact
  EuclideanMetricSeparability MeasureApproximateTangentUP MeasureApproximateTangentCriterion
  MeasureUP MeasureBasic MeasureRestriction RadonMeasureUP RadonSupport
  MeasureSupport MeasureSupportLaws MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardVarifoldBlowup AllardVarifoldTangents AllardWeakConvergence
  AllardOrthogonalProjectors AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BlowupSupport.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Variables (V W : set GB -> \bar R) (a : X).
Local Notation mu := (varifold_weight V).
Local Notation rho := (varifold_weight W).

(** Source for [aer_tangent_support_subset]: blueprint thm:main.
    Compare the proof of [allard_5_5_plane_directions_in_tangent].
    A ball about a support point has positive limiting mass. Its
    inverse image lies in the corresponding cone of directions. *)
Lemma aer_tangent_support_subset :
  is_varifold V -> varifold_tangents V a W ->
  measure_support rho `<=` measure_approximate_tangent_cone hN mu k a.
Proof.
move=> is_V tangent v supported.
have [measure_mu _] := allard_3_1 is_V.
have [is_W [c [c0 infinite weak]]] :=
  (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
have [measure_rho radon_rho] := allard_3_1 is_W.
have is_V_ i := @varifold_blowup_varifold R n k V a (c i) is_V (c0 i).
have weight_weak := varifold_weight_weak_cvg is_V_ is_W weak.
have [D [countable_D dense_D]] := euclidean_metric_separable R n.
have [open_bound _] := (allard_2_6_2_c countable_D dense_D
  (@euclidean_metric_locally_compact R n) (fun i => varifold_weight_allard_radon (is_V_ i))
  (varifold_weight_allard_radon is_W)).1 weight_weak.
apply/(@measure_approximate_tangent_directional_criterion R E N hN mu k a v measure_mu).
move=> e e0.
pose G := @metric_open_ball R X v e.
have open_G := @metric_open_ball_open R X v e.
have vG : G v by change (mdist v v < e); rewrite mdistxx.
have positive := (measure_support_positive_neighborhood measure_rho
  (measure_support_specification rho) v).1 supported G open_G vG.
pose b := N v+e.
have b0 : 0 < b := ltr_pwDr e0 (inner_norm_nonnegative IP v).
have G_b : G `<=` metric_closed_ball (0:X) b.
  move=> x Gx.
  change (mdist (0:X) x <= b).
  apply: le_trans (metric_triangle (0:X) v x) _.
  rewrite inner_metric_distanceE sub0r inner_normN; exact: lerD (lexx _) (ltW Gx).
have finite : rho G \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_rho _)).
  exact: le_lt_trans (measure_mono measure_rho G_b)
    (radon_compact_finite radon_rho (@euclidean_closed_metric_ball_compact R n 0 b)).
pose half := fine (rho G)/2.
have mass0 : 0 < fine (rho G) by move: positive; rewrite -(fineK finite) lte_fin.
have half0 : 0 < half by rewrite /half divr_gt0.
have half_lt : (half%:E < rho G)%E.
  rewrite -(fineK finite) lte_fin /half ltr_pdivrMr ?ltr0n //.
  by rewrite -[fine (rho G) in ltLHS]mulr1 ltr_pM2l ?ltr1n.
have [I _ large] := limn_einf_gt (lt_le_trans half_lt (open_bound G open_G)).
pose Dv := approximate_direction_cone N a v e.
pose nu := measure_restrict mu Dv.
have measure_nu := measure_restrict_is_measure measure_mu Dv.
change (is_true (0 < upper_metric_density k nu a)%E).
rewrite ltNge; apply/negP=> nonpos.
have zero : upper_metric_density k nu a = 0%E.
  apply/le_anti/andP; split=> //.
  exact: (@metric_densities_nonnegative R X k nu a measure_nu).2.
have density := (@metric_density_zero_iff_upper_zero R X k nu a measure_nu).2 zero.
have power0 := exprn_gt0 k b0.
have [t [t0 small]] := metric_zero_density_small_power_mass measure_mu density
  (divr_gt0 half0 power0).
have /cvgryPgt /(_ (b/t)) [J _ beyond] := infinite.
pose i := maxn I J.
have x0 := c0 i.
have b_small : 0 < b/c i <= t.
  apply/andP; split; first by rewrite divr_gt0.
  have far : b/t < c i := beyond i (leq_maxr _ _).
  move: far; rewrite (ltr_pdivrMr (c i) b t0).
  by rewrite (ler_pdivrMr t b x0) [t*c i]mulrC; exact: ltW.
have sub : [set x : X | G (c i *: (x-a))] `<=` Dv `&` metric_closed_ball a (b/c i).
  move=> x Gx; split.
  - exists (c i); split=> //.
    change (N (c i *: (x-a)-v) < e).
    change (is_true (mdist v (c i *: (x-a) : X) < e)) in Gx.
    by move: Gx; rewrite inner_metric_distanceE -[v- _]opprB inner_normN.
  have near := G_b _ Gx.
  change (is_true (mdist (0:X) (c i *: (x-a) : X) <= b)) in near.
  rewrite inner_metric_distanceE sub0r inner_normN inner_normZ (gtr0_norm x0) in near.
  change (is_true (mdist a x <= b/c i)).
  by rewrite inner_metric_distanceE -[a-x]opprB inner_normN ler_pdivlMr // mulrC.
have bound := le_trans (measure_mono measure_mu sub) (small _ b_small).
have pos : (0 <= ((c i)^+k)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
have exceed := large i (leq_maxl _ _).
rewrite (@varifold_blowup_weight R n k V a (c i) G is_V x0) in exceed.
have := lt_le_trans exceed (lee_wpmul2l pos bound).
rewrite -EFinM lte_fin exprMn exprVn.
by rewrite [half / _ * _]mulrA divfK ?gt_eqF // mulrC divfK ?gt_eqF ?exprn_gt0 ?ltxx.
Qed.

(** Source for [aer_tangent_carried_by_plane]: blueprint thm:main.
    A Radon measure is carried by its support. *)
Lemma aer_tangent_carried_by_plane (T : projection_grassmann R n k) :
  is_varifold V -> varifold_tangents V a W ->
  partial_function_graph (@approximate_tangent_plane R n k mu) a T ->
  measure_almost_everywhere rho [set v : X | (set_val T : Hom E E) v = v].
Proof.
move=> is_V tangent /approximate_tangent_planeE plane.
have [is_W _] := (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
have [measure_rho radon_rho] := allard_3_1 is_W.
apply: (measure_null_subset measure_rho _ (radon_support_complement_null measure_rho radon_rho)).
move=> v outside supported; apply: outside.
have direction := aer_tangent_support_subset is_V tangent supported.
rewrite plane in direction.
have [w <-] := direction.
exact: orthogonal_projector_idempotent (projection_grassmannP T) w.
Qed.
End BlowupSupport.
