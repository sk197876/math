(** Allard (1972), use of 5.4 in 5.5(1), p. 451.
    The mass of a lower density stratum tends to zero on
    bounded sets after blowing up a point where its relative
    mass tends to zero. The same density defines the stratum
    before and after the similarity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype sequences lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities PositiveRadiusLimits PositiveRadiusFiniteApproximation
  MeasureUP MeasureBasic PartialFunctionUP PartialFunctionBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardVarifoldBlowup AllardLocalVarifoldSimilarity AllardBlowupMetricDensity
  AllardDensityExistence AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentSequenceDensityStratum.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation B := (@metric_closed_ball R X).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variables (W : set GB -> \bar R) (a : X) (c : nat -> R) (s d t : R).
Local Notation mu := (varifold_weight W).
Local Notation W_ j := (varifold_blowup W a (c j)).
Local Notation mu_ j := (varifold_weight (W_ j)).
Local Notation G := (metric_open_ball (0:X) s).
Local Notation low v := (partial_function_preimage (metric_density k v) [set x | (x < t%:E)%E]).

Theorem allard_5_5_tangent_sequence_density_stratum :
  is_varifold W -> (forall j, 0 < c j) -> c @ \oo --> +oo -> 0 < s -> 0 <= d ->
  (upper_metric_density k mu a <= d%:E)%E ->
  (positive_radius_upper_limit (fun r => (mu (low mu `&` B a r) / mu (B a r))%E) <= 0)%E ->
  limn_esup (fun j => mu_ j (G `&` low (mu_ j))) = 0%E.
Proof.
move=> is_W c0 infinite s0 d0 upper ratio_zero.
have [measure_mu _] := allard_3_1 is_W.
have [e [e0 all_weight]] := positive_radius_upper_finite_approximation upper ltr01.
pose D := (d+1)*(alpha*s^+k).
have d1 : 0 < d+1 by lra.
have D0 : 0 < D := mulr_gt0 d1 (metric_ball_density_denominator_positive k s0).
apply/le_anti/andP; split.
- apply: limn_esup_le=> b bE0.
  have b0 : 0 < b by move: bE0; rewrite lte_fin.
  have quotient0 : 0 < b/D by rewrite divr_gt0.
  have [v [v0 all_stratum]] := positive_radius_upper_finite_approximation ratio_zero quotient0.
  pose delta := Num.min e v.
  have delta0 : 0 < delta by rewrite /delta lt_min e0 v0.
  have /cvgryPgt far := infinite.
  apply: (filterS _ (far (s/delta)))=> j large.
  pose rho := s/c j.
  have rho0 : 0 < rho by rewrite /rho divr_gt0.
  have small : rho < delta.
    by move: large; rewrite /rho !ltr_pdivrMr ?delta0 ?c0 // mulrC.
  have /andP [re rv] : (rho < e) && (rho < v) by move: small; rewrite /delta lt_min.
  have den := metric_ball_density_denominator_positive k rho0.
  have weight := all_weight rho (andb_true_intro (conj rho0 re)).
  rewrite /metric_ball_density inver (gt_eqF den) (lee_pdivrMr _ _ den) -EFinM in weight.
  have finite : mu (B a rho) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)); exact: le_lt_trans weight (ltry _).
  have stratum := all_stratum rho (andb_true_intro (conj rho0 rv)).
  rewrite add0r in stratum.
  have mass := allard_ratio_le (measure_nonnegative measure_mu _) (measure_nonnegative measure_mu _) finite stratum.
  rewrite (varifold_blowup_weight _ _ is_W (c0 j)).
  have sub : [set x : X | (G `&` low (mu_ j)) (allard_similarity (c j) a x)] `<=` low mu `&` B a rho.
    move=> x [inside [q [density_q low_q]]]; split.
    - exists q; split=> //.
      exact: (@allard_blowup_metric_density R n k W a (c j) x q is_W (c0 j)).1 density_q.
    - have centre : allard_similarity (c j) a a = (0:X) by rewrite /allard_similarity subrr scaler0.
      apply: ltW; move: inside.
      change (mdist (0:X) (allard_similarity (c j) a x) < s -> mdist a x < rho).
      rewrite -centre (@allard_similarity_distance R n (c j) a (c0 j)).
      by rewrite /rho ltr_pdivlMr ?c0 // (mulrC (mdist a x) (c j)).
  have scale0 : (0 <= (c j^+k)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
  have small0 : (0 <= (b/D)%:E)%E by rewrite lee_fin ltW.
  have first := lee_wpmul2l scale0 (@measure_mono R X mu measure_mu _ _ sub).
  have second := lee_wpmul2l scale0 (le_trans mass (lee_wpmul2l small0 weight)).
  apply: le_trans first (le_trans second _).
  rewrite -!EFinM lee_fin.
  have cancel : c j^+k * rho^+k = s^+k.
    by rewrite -exprMn /rho [c j*(s/c j)]mulrC divfK ?gt_eqF.
  have regroup : c j^+k*(b/D*((d+1)*(alpha*rho^+k))) = b/D*((d+1)*(alpha*(c j^+k*rho^+k))) by ring.
  by rewrite regroup cancel -/D divfK ?gt_eqF.
- rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
  have measure_N := (allard_3_1 (varifold_blowup_varifold a is_W (c0 N))).1.
  apply: le_trans (measure_nonnegative measure_N _) _.
  by apply: ereal_sup_ubound; exists N=> //; exact: leqnn.
Qed.

End TangentSequenceDensityStratum.
