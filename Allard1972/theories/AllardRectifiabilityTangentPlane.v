(** Allard (1972), proof of 5.5(1), p. 451.
    At a point of positive density with a vanishing
    rescaled variation, apply 5.4 to lower density strata
    of the blowup sequence. The limit satisfies 5.3 on
    every centred ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities MetricClosedBalls CoveringFamilyUP
  PartialFunctionUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  RadonMeasureUP ExtendedRealOrderTopology PositiveRadiusLimits.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardVarifoldBlowup AllardVarifoldTangents AllardFirstVariationBlowup AllardFirstVariationFunctional
  AllardMonotonicityDensity AllardRectifiabilityTangentLowerDensity
  AllardTangentOriginMass AllardTangentPlaneAssembly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RectifiabilityTangentPlane.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation GA := (projection_grassmann R n k.+1).
Local Notation B := (@metric_closed_ball R X).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation eta := (@total_first_variation R n k.+1).
Variables (V W : set GB -> \bar R) (a : X) (d : R).
Local Notation mu := (varifold_weight V).
Local Notation rho := (varifold_weight W).
Local Notation low t := (partial_function_preimage (metric_density k.+1 mu)
  [set x | (x < (t:R)%:E)%E]).

Theorem allard_5_5_tangent_is_plane :
  is_varifold V -> is_radon_measure (eta V) -> varifold_tangents V a W ->
  0 < d -> partial_function_graph (metric_density k.+1 mu) a d%:E ->
  upper_metric_density k (eta V) a = 0%E ->
  (forall c, c < d ->
    (positive_radius_upper_limit (fun r => (mu (low c `&` B a r) / mu (B a r))%E) <= 0)%E) ->
  exists T : GA, forall A, W A = (d%:E * @set_varifold R n k.+1 (F T) A)%E.
Proof.
move=> is_V radon_eta tangent d0 density zero approx.
have [is_W _] := (@varifold_tangents_blowup R n k.+1 V a W is_V).1 tangent.
have measure_W := (allard_3_1 is_W).1.
have stationary := @allard_4_12_2 R n k V W a is_V zero tangent.
have [normalised support_0] := @allard_3_4_2_open_origin_mass R n k.+1 V W a d
  is_V tangent density d0.
apply: (@allard_5_5_assemble_tangent_plane R n k.+1 W d (ltn0Sn k)
  d0 is_W stationary normalised support_0).
move=> s s0; pose U := @metric_open_ball R X (0 : X) s.
pose c i := d-d/i.+2%:R.
have range i : 0 < c i < d.
  have inv0 : 0 < d/i.+2%:R by rewrite divr_gt0 ?ltr0n.
  have small : d/i.+2%:R < d.
    by rewrite ltr_pdivrMr ?ltr0n // -[d in ltLHS]mulr1 ltr_pM2l ?ltr1n.
  by rewrite /c subr_gt0 small ltrBlDr ltrDl inv0.
have ae i : measure_almost_everywhere_on rho U
    [set x : X | ((c i)%:E <= lower_metric_density k.+1 rho x)%E].
  have [c0 small] := andP (range i).
  have upper : (upper_metric_density k.+1 mu a <= d%:E)%E.
    by rewrite ((@metric_density_graph R X k.+1 mu a d%:E).1 density).1.
  exact: (@allard_5_5_tangent_lower_density_on_ball R n k V W a s d (c i)
    is_V radon_eta tangent s0 (ltW d0) c0 upper zero (approx _ small)).
have all_ae := @measure_almost_everywhere_countable R X nat rho measure_W setT
  (fun i => [set x : X | U x -> ((c i)%:E <= lower_metric_density k.+1 rho x)%E])
  (countableP _) (fun i _ => (measure_almost_everywhere_on_implication _ _ _).1 (ae i)).
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono measure_W _ all_ae)=> x at_x Ux.
change (is_true (d%:E <= lower_metric_density k.+1 rho x)%E).
rewrite leNgt; apply/negP=> too_small.
have [q [xq qd]] := @extended_rationals_order_dense R _ _ too_small.
have below : (ratr q : R) < d by move: qd; rewrite lte_fin.
have gap0 : 0 < d-ratr q by rewrite subr_gt0.
have [i eventually] := @allard_radius_sequence_small R d (d-ratr q) (ltW d0) gap0.
have qc : (ratr q : R) < c i.
  by rewrite /c ltrBrDl; move: (eventually i (leqnn i)); rewrite ltrBrDr.
have cx := at_x i Logic.I Ux.
have compare := lt_le_trans xq (ltW (lt_le_trans (ltac:(by rewrite lte_fin) :
  ((ratr q : R)%:E < (c i)%:E)%E) cx)).
by move: compare; rewrite ltxx.
Qed.

End RectifiabilityTangentPlane.
