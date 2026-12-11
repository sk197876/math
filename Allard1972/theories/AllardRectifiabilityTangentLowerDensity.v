(** Allard (1972), use of 5.4 in 5.5(1), p. 451.
    On each fixed open ball, the blowup sequence has vanishing
    variation and vanishing mass in every lower density stratum.
    Apply 5.4 on a common tail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities EuclideanClosedBallCompact
  PositiveRadiusLimits MeasureUP MeasureBasic RadonMeasureUP PartialFunctionUP
  MeasureAlmostUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardVarifoldBlowup AllardVarifoldTangents AllardFirstVariationFunctional AllardFirstVariationBlowup
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalWeightRegularity AllardCompactnessStatement
  AllardRectifiabilityCriterion AllardWholeSpaceVarifold AllardWeakDensityLowerBound
  AllardExtendedLimits AllardTangentSequenceVariation AllardTangentSequenceDensityStratum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RectifiabilityTangentLowerDensity.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation WS := (allard_weak_space R GB).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L := (@metric_subset R GB (pi @^-1` [set: X])).
Variables (W C : set GB -> \bar R) (a : X) (s d t : R).
Local Notation B := (@metric_closed_ball R X).
Local Notation eta := (@total_first_variation R n k.+1).
Local Notation local := (@allard_whole_space_varifold R n k.+1).
Local Notation variation := (@allard_local_total_first_variation R n k.+1 setT).
Local Notation G := (metric_open_ball (0:X) s).
Local Notation mu := (varifold_weight W).
Local Notation low v := (partial_function_preimage (metric_density k.+1 v) [set x | (x < t%:E)%E]).

Theorem allard_5_5_tangent_lower_density_on_ball :
  is_varifold W -> is_radon_measure (eta W) -> varifold_tangents W a C ->
  0 < s -> 0 <= d -> 0 < t -> (upper_metric_density k.+1 mu a <= d%:E)%E ->
  upper_metric_density k (eta W) a = 0%E ->
  (positive_radius_upper_limit (fun r => (mu (low mu `&` B a r) / mu (B a r))%E) <= 0)%E ->
  measure_almost_everywhere_on (varifold_weight C) G [set x | (t%:E <= lower_metric_density k.+1 (varifold_weight C) x)%E].
Proof.
move=> is_W radon_eta tangent s0 d0 t0 upper eta_density stratum.
have [is_C [c [c0 infinite weak]]] := (@varifold_tangents_blowup R n k.+1 W a C is_W).1 tangent.
pose W_ j := varifold_blowup W a (c j).
have is_W_ j := varifold_blowup_varifold a is_W (c0 j).
have open_G : open G := metric_open_ball_open (0:X) s.
have var_limit := @allard_5_5_tangent_sequence_variation R n k W a c s is_W c0 infinite s0 eta_density.
have [N _ var_small] := limn_esup_lt (u := fun j => eta (W_ j) G) (c := (1:R)%:E)
  ltac:(by rewrite var_limit lte_fin ltr01).
pose Wtail j := W_ (j+N)%N.
pose cs j := c (j+N)%N.
have cs0 j : 0 < cs j := c0 _.
have cs_inf : cs @ \oo --> +oo by rewrite /cs cvg_shiftn.
have weak_tail : (Wtail : nat -> WS) @ \oo --> (C : WS) by rewrite /Wtail cvg_shiftn.
have weak_local := @allard_whole_space_varifold_weak R n k.+1 Wtail C
  (fun j => is_W_ (j+N)%N) is_C weak_tail.
have is_local j := allard_whole_space_varifold_radon (is_W_ (j+N)%N).
have finite_local j K : compact K -> K `<=` setT -> (variation (local (Wtail j)) K < +oo)%E.
  move=> compact_K _.
  have [l inside] := allard_compact_origin_ball compact_K.
  pose r : R := l.+1%:R.
  pose H := metric_open_ball (0:X) r.
  have open_H : open H := metric_open_ball_open (0:X) r.
  have K_H : K `<=` H.
    by move=> x Kx; apply: le_lt_trans (inside x Kx) _; rewrite /r ltr_nat.
  have to_H := @measure_mono R X _ (allard_local_total_first_variation_is_measure (is_local j)) K H K_H.
  apply: le_lt_trans to_H _.
  rewrite (allard_whole_space_variation_open (is_W_ (j+N)%N) open_H).
  apply: le_lt_trans (@varifold_blowup_first_variation_bound R n k.+1 W a (cs j) r is_W (cs0 j)) _.
  have finite : (eta W (B a (r/cs j)) < +oo)%E := radon_compact_finite radon_eta
    (@euclidean_closed_metric_ball_compact R n a (r/cs j)).
  have nonneg := measure_nonnegative (total_first_variation_is_measure is_W) (B a (r/cs j)).
  have finite_num : eta W (B a (r/cs j)) \is a fin_num by rewrite ge0_fin_numE.
  by rewrite -(fineK finite_num) -EFinM ltry.
have limit_stratum := @allard_5_5_tangent_sequence_density_stratum R n k.+1 W a cs s d t
  is_W cs0 cs_inf s0 d0 upper stratum.
have h := @allard_5_4_joint_sequence R n k.+1 setT G t (fun j => local (Wtail j)) (local C) 1
  openT open_G (@subsetT X G) t0 is_local (allard_whole_space_varifold_radon is_C) finite_local weak_local.
have weights V : @local_varifold_weight R n k.+1 setT (local V) = varifold_weight V.
  by rewrite /local_varifold_weight allard_whole_space_varifold_ambient.
have small j : (variation (local (Wtail j)) G <= (1:R)%:E)%E.
  rewrite (allard_whole_space_variation_open (is_W_ (j+N)%N) open_G).
  exact: ltW (var_small _ (leq_addl j N)).
have stripped : limn_esup (fun j => @local_varifold_weight R n k.+1 setT (local (Wtail j))
    (G `&` low (@local_varifold_weight R n k.+1 setT (local (Wtail j))))) = 0%E.
  have -> : (fun j => @local_varifold_weight R n k.+1 setT (local (Wtail j))
      (G `&` low (@local_varifold_weight R n k.+1 setT (local (Wtail j))))) =
      (fun j => varifold_weight (varifold_blowup W a (cs j))
        (G `&` low (varifold_weight (varifold_blowup W a (cs j)))))
    by apply: funext=> j; rewrite !weights.
  exact: limit_stratum.
by move: (h small stripped); rewrite weights.
Qed.

End RectifiabilityTangentLowerDensity.
