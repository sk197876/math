(** Federer (1969), 4.5.5, p. 477. A nonempty open cone invariant
    under positive dilations about a has positive n-dimensional
    density at a. The proof uses the scaled unit-ball portion. *)
From mathcomp Require Import all_boot all_order all_algebra ring boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric AffineDilation ProjectedVolumeDilation
  MetricClosedBalls MetricDensities MetricDensityZero
  EuclideanLebesgueDimensions EuclideanClosedBallVolume EuclideanBallVolume
  MetricDensityNumericalBounds
  EuclideanOpenPositiveMass MeasureUP MeasureBasic MeasureRestriction
  PartialFunctionUP ExtendedRealBounds PositiveRadiusLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenDilationConeDensity.
Variable R : realType.
Variable n : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation dil := (@affine_dilation R (R_n R n)).

(** Source for [gauss_green_dilation_difference]: dilation about a
    scales a displacement from a, as used in Federer 4.5.5, p. 477. *)
Lemma gauss_green_dilation_difference (a x : X) (r : R) :
  dil a r x - a = r *: (x - a).
Proof.
rewrite /affine_dilation scalerBl scale1r scalerBr -!addrA.
by rewrite [a + (- (r *: a) + _)]addrCA
  [a + (r *: x + -a)]addrCA subrr addr0 addrC.
Qed.

(** Source for [gauss_green_open_cone_not_zero_density]: a nonempty
    open dilation cone cannot be one of the zero-density errors
    in the exterior-normal uniqueness argument, 4.5.5, p. 477. *)
Lemma gauss_green_open_cone_not_zero_density (W : set X) (a x : X) :
  open W -> W x ->
  (forall r y, 0 < r -> W y -> W (dil a r y)) ->
  ~ partial_function_graph (metric_density n (measure_restrict Leb W)) a 0%E.
Proof.
move=> hW hx hDil hZero.
pose E := W `&` [set y : X | mdist a y < 1].
have hE : open (E : set X) := openI hW (metric_open_ball_open a 1).
pose t := (NX (x - a) + 1)^-1.
have ht : 0 < t.
  rewrite /t invr_gt0.
  exact: ltr_wpDl (inner_norm_nonnegative _ _) ltr01.
have hEt : E (dil a t x).
  split; first exact: hDil t x ht hx.
  rewrite /= inner_metric_distanceE
    -[a - dil a t x]opprB inner_normN gauss_green_dilation_difference
    inner_normZ (ger0_norm (ltW ht)) /t.
  have hDen : 0 < NX (x-a) + 1 := ltr_wpDl (inner_norm_nonnegative _ _) ltr01.
  by rewrite mulrC ltr_pdivrMr // mul1r ltrDl.
have hPos := euclidean_open_positive_mass hE hEt.
have hFin : Leb E \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm E)).
  apply: le_lt_trans (measure_mono hm (B := metric_closed_ball a 1) _) _.
  - by move=> y [_ hy]; exact: ltW hy.
  by rewrite euclidean_closed_ball_normalized_volume ?ler01 // ltry.
pose k := fine (Leb E).
have eK : Leb E = k%:E by rewrite /k fineK.
have hk : 0 < k by move: hPos; rewrite eK lte_fin.
pose alpha := euclidean_unit_ball_volume R n.
have hAlpha : 0 < alpha := (euclidean_unit_ball_volumeE R n).2.
pose eps := k / (alpha * 2).
have heps : 0 < eps by rewrite /eps divr_gt0 // mulr_gt0 // ltr0n.
pose nu := measure_restrict Leb W.
have hnu : is_measure nu := measure_restrict_is_measure hm W.
have eZero := (@metric_density_zero_iff_upper_zero R X n nu a hnu).1 hZero.
have [s [hs hSmall]] :=
  (@metric_upper_density_zero_iff_small R X n nu a hnu).1 eZero eps heps.
pose r := s / 2.
have hr : 0 < r < s by apply/andP; split; rewrite /r; lra.
have hrp := (andP hr).1.
have hImage : dil a r @` E `<=` W `&` metric_closed_ball a r.
  move=> y [v [hv hvB] <-]; split; first exact: hDil r v hrp hv.
  rewrite /metric_closed_ball /= inner_metric_distanceE
    -[a - dil a r v]opprB inner_normN gauss_green_dilation_difference
    inner_normZ (ger0_norm (ltW hrp)).
  have hN : NX (v-a) <= 1.
    by move: hvB; rewrite /= inner_metric_distanceE
      -[a - v]opprB inner_normN => /ltW.
  have h := ler_wpM2l (ltW hrp) hN.
  by rewrite mulr1 in h.
have hLower := @measure_mono R _ Leb hm _ _ hImage.
rewrite euclidean_affine_dilation_volume (ger0_norm (ltW hrp)) eK
  -EFinM in hLower.
have hBound := @metric_ball_density_value_bound R X n nu a r eps hrp (hSmall r
  hr).
have hContr := le_trans hLower hBound.
rewrite lee_fin [r ^+ n * k]mulrC mulrA
  (ler_pM2r (exprn_gt0 n hrp)) /eps in hContr.
have he : (k / (alpha * 2)) * alpha = k / 2.
  field; by rewrite (gt_eqF hAlpha).
rewrite he in hContr; clear -hk hContr; lra.
Qed.
End GaussGreenDilationConeDensity.
