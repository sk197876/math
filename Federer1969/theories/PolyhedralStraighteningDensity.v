(** Federer (1969), 4.2.19, p. 416, lines 15-21: "Abbreviating
    C_r = B(b, t r) /\ B and observing that
      ||R|| B(b, t r) / [alpha(m) r^m] -> t^m Theta^m(||R||, b),
      ||R|| [B(b, r) ~ C_r] / ||R|| B(b, r) -> 1 - t^m   as r -> 0+,
    we obtain arbitrarily small positive numbers r such that
      ||R|| [B(b, r) ~ C_r] < 2 (1 - t^m) ||R|| B(b, r)."
    The file proves the estimate used for this, for every sufficiently
    small r > 0: since B(b, r) ~ C_r is contained in
    [B(b, r) ~ B(b, t r)] \/ [B(b, t r) ~ B],
      ||R|| B(b, r) - ||R|| B(b, t r) + ||R|| [B(b, t r) ~ B]
        < 2 (1 - t^m) ||R|| B(b, r),
    whenever 0 < Theta^m(||R||, b) < oo and
    Theta^m(||R|| restr (R^n ~ B), b) = 0 (2.10.19, p. 181). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentMassSealed NormalCurrentsUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed MeasureUP
  MeasureBasic MeasureRestriction MetricClosedBalls MetricDensities
  MetricDensityZero MetricDensityNumericalBounds PositiveRadiusLimits
  PositiveRadiusFiniteApproximation EuclideanBallVolume PartialFunctionUP
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityBallMass
  BoundaryRectifiabilityDensityNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Variable T : C m.
Hypothesis hN : @is_normal_current R h2 n Full hFull m T.
Local Notation hT := hN.1.1.
Local Notation gamma := (@inner_variation R h2 n j T hN).

(** Source for [straightening_density_radius]: Federer 4.2.19, p. 416,
    lines 15-21: if Theta^m(||R||, b) = q with 0 < q < oo and
    Theta^m(||R|| restr (R^n ~ B), b) = 0, then for all small r > 0
      ||R|| B(b, r) - ||R|| B(b, t r) + ||R|| [B(b, t r) ~ B]
        < 2 (1 - t^m) ||R|| B(b, r);
    the left side bounds ||R|| [B(b, r) ~ C_r] for
    C_r = B(b, t r) /\ B. *)
Lemma straightening_density_radius (b : X) (B : set X) (q t : R) :
  0 < q -> 0 < t < 1 ->
  partial_function_graph (@metric_density R IT m gamma) (b : IT) q%:E ->
  partial_function_graph
    (@metric_density R IT m (measure_restrict gamma (~` B))) (b : IT) 0%E ->
  exists d : R, 0 < d /\ forall r : R, 0 < r < d ->
    exists c : R,
      gamma (~` B `&` metric_closed_ball (b : IT) (t * r)) = c%:E /\
      ball_mass hT b r - ball_mass hT b (t * r) + c <
        2 * (1 - t ^+ m) * ball_mass hT b r.
Proof.
move=> hq /andP [ht0 ht1] [hUp hLow] [hUp0 _].
have hgm := inner_variation_measure hN.
have hgF := inner_variation_finite hN.
have hv (r' : R) : gamma (metric_closed_ball (b : IT) r') =
    (ball_mass hT b r')%:E := @inner_variation_ball R h2 n j T hN b r'.
pose s := t ^+ m.
have hs0 : 0 <= s by rewrite /s exprn_ge0 // ltW.
have hs1 : s < 1 by rewrite /s exprn_ilt1 // ltW.
pose e := q * (1 - s) / 8.
have he : 0 < e by rewrite /e divr_gt0 // mulr_gt0 // subr_gt0.
pose a := euclidean_unit_ball_volume R m.
have ha : 0 < a := (euclidean_unit_ball_volumeE R m).2.
have hUp' : (positive_radius_upper_limit
    (metric_ball_density m gamma (b : IT)) <= q%:E)%E.
  by rewrite /upper_metric_density in hUp; rewrite hUp.
have hLow' : (q%:E <= positive_radius_lower_limit
    (metric_ball_density m gamma (b : IT)))%E.
  by rewrite /lower_metric_density in hLow; rewrite hLow.
have [d1 [hd1 h1]] := positive_radius_upper_finite_approximation hUp' he.
have [d2 [hd2 h2']] := positive_radius_lower_finite_approximation hLow' he.
have [d3 [hd3 h3]] := (metric_upper_density_zero_iff_small m (b : IT)
  (measure_restrict_is_measure hgm (~` B))).1 hUp0 e he.
exists (Num.min d1 (Num.min d2 d3)); split.
  by rewrite !lt_min hd1 hd2 hd3.
move=> r /andP [hr hrd]; move: hrd.
rewrite !lt_min=> /andP [hrd1 /andP [hrd2 hrd3]].
have htr : 0 < t * r by rewrite mulr_gt0.
have htr1 : t * r < r by rewrite -[X in _ < X]mul1r ltr_pM2r.
have htrd2 : t * r < d2 := lt_trans htr1 hrd2.
have htrd3 : t * r < d3 := lt_trans htr1 hrd3.
pose P := a * r ^+ m.
have hP : 0 < P by rewrite /P mulr_gt0 // exprn_gt0.
have hPt : a * (t * r) ^+ m = s * P by rewrite /P /s exprMn mulrCA.
have hqe : ((q - 2 * e)%:E < (q - e)%:E)%E by rewrite lte_fin; lra.
have hBr : (ball_mass hT b r <= (q + e) * P)%R.
  have h1r : (metric_ball_density m gamma (b : IT) r <= (q + e)%:E)%E.
    by apply: h1; rewrite hr hrd1.
  by rewrite -lee_fin -hv; exact: (metric_ball_density_value_bound hr h1r).
have hBr' : ((q - 2 * e) * P < ball_mass hT b r)%R.
  have h2r : ((q - e)%:E <= metric_ball_density m gamma (b : IT) r)%E.
    by apply: h2'; rewrite hr hrd2.
  rewrite -lte_fin -hv.
  exact: (metric_ball_density_value_large hr (lt_le_trans hqe h2r)).
have hBtr : ((q - 2 * e) * (s * P) < ball_mass hT b (t * r))%R.
  have h2r : ((q - e)%:E <=
      metric_ball_density m gamma (b : IT) (t * r))%E.
    by apply: h2'; rewrite htr htrd2.
  rewrite -lte_fin -hv -hPt.
  exact: (metric_ball_density_value_large htr (lt_le_trans hqe h2r)).
have hRes : (gamma (~` B `&` metric_closed_ball (b : IT) (t * r)) <=
    (e * (s * P))%:E)%E.
  have h3r : (metric_ball_density m (measure_restrict gamma (~` B))
      (b : IT) (t * r) <= e%:E)%E.
    by apply: h3; rewrite htr htrd3.
  rewrite -hPt.
  exact: (metric_ball_density_value_bound htr h3r).
have hc0 : (0 <= gamma (~` B `&` metric_closed_ball (b : IT) (t * r)))%E.
  exact: measure_nonnegative hgm _.
pose c := fine (gamma (~` B `&` metric_closed_ball (b : IT) (t * r))).
have hcE : gamma (~` B `&` metric_closed_ball (b : IT) (t * r)) = c%:E.
  by rewrite /c fineK // ge0_fin_numE // (le_lt_trans hRes (ltry _)).
exists c; split=> //.
have hc : c <= e * (s * P) by rewrite -lee_fin -hcE.
have hk : 2 * (1 - s) * ((q - 2 * e) * P) < 2 * (1 - s) * ball_mass hT b r.
  by rewrite ltr_pM2l // mulr_gt0 // subr_gt0.
have hkey : 2 * (1 - s) * ((q - 2 * e) * P) -
    ((q + e) * P - (q - 2 * e) * (s * P) + e * (s * P)) =
    q * (1 - s) * (3 + s) / 8 * P.
  by rewrite /e; field.
have hkey0 : 0 <= q * (1 - s) * (3 + s) / 8 * P.
  apply: mulr_ge0; last exact: ltW.
  apply: divr_ge0=> //; apply: mulr_ge0; last by lra.
  by apply: mulr_ge0; [exact: ltW | lra].
rewrite -/s; clearbody s e P c.
by clear -hBr hBtr hc hk hkey hkey0; lra.
Qed.
End PolyhedralStraighteningDensity.
