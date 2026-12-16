(** Allard and Almgren (1976), Sections 2 and 3(1), pp. 87–89.
    The radial test vanishes at its centre. Even if the first
    variation has a point mass there, radial monotonicity on a
    ball otherwise free of first variation excludes a weight atom. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology set_interval ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Bilinear Hom MetricClosedBalls EuclideanClosedBallCompact RealMetricBackground LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MeasurePushforward
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral MeasureConullZeroIntegral
  SubsetIntegralAlmostZero RadialHolderExtensionPolar PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  RealExponentialUP RealExponentialLaws RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional AllardRadialTranslation
  AllardRadialMonotonicity AllardRadialKappa AllardRadialVariationCumulative AllardRadialMeasureData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsNoAtom.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation S := (real_line_metric R).
Local Notation K x s := (@metric_closed_ball R X x s).
Local Notation leb := (@lebesgue_scalar_measure R).
Local Notation exp := (@RealExponential.exponential R).

Theorem allard_almgren_3_1_no_weight_atom_at_origin (V : set GB -> \bar R) (s : R) :
  is_varifold V -> is_radon_measure (total_first_variation V) -> 0 < s ->
  total_first_variation V (K (0:X) s `\` [set (0:X)]) = 0%E -> varifold_weight V [set (0:X)] = 0%E.
Proof.
move=> is_V radon_variation s0 variation_zero.
pose nu := total_first_variation V.
pose mu := varifold_weight V.
have [measure_mu radon_mu] := allard_3_1 is_V.
have measure_nu := total_first_variation_is_measure is_V.
have finite_ball p : mu (K (0:X) p) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
  exact: (radon_compact_finite radon_mu (@euclidean_closed_metric_ball_compact R n 0 p)).
have singleton_ball p : 0 <= p -> [set (0:X)] `<=` K (0:X) p.
  by move=> p0 x ->; rewrite /metric_closed_ball /mkset mdistxx.
have finite_singleton : mu [set (0:X)] \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
  apply: le_lt_trans (measure_mono measure_mu (singleton_ball s (ltW s0))) _.
  exact: (radon_compact_finite radon_mu (@euclidean_closed_metric_ball_compact R n 0 s)).
pose atom := fine (mu [set (0:X)]).
pose mass p := fine (mu (K (0:X) p)).
have atom0 : 0 <= atom := fine_ge0 (measure_nonnegative measure_mu _).
have atom_le p : 0 <= p -> atom <= mass p.
  move=> p0.
  have bound : (mu [set (0%R:X)] <= mu (K (0%R:X) p))%E := measure_mono measure_mu (singleton_ball p p0).
  have atom_eq : atom%:E = mu [set (0%R:X)] := fineK finite_singleton.
  have mass_eq : (mass p)%:E = mu (K (0%R:X) p) := fineK (finite_ball p).
  by move: bound; rewrite -atom_eq -mass_eq lee_fin.
change (mu [set (0%R:X)] = 0%E).
rewrite -(fineK finite_singleton); congr (_%:E).
apply/eqP; rewrite eq_le atom0 andbT leNgt; apply/negP=> positive.
have mass_s_pos := lt_le_trans positive (atom_le s (ltW s0)).
pose r := s*atom/(mass s+1).
have denom0 : 0 < mass s+1 := ltr_wpDl (ltW mass_s_pos) ltr01.
have r0 : 0 < r := divr_gt0 (mulr_gt0 s0 positive) denom0.
have rs : r < s.
  rewrite /r ltr_pdivrMr // ltr_pM2l //.
  have less : mass s < mass s+1 by rewrite ltrDl ltr01.
  exact: le_lt_trans (atom_le s (ltW s0)) less.
have r_mass0 := lt_le_trans positive (atom_le r (ltW r0)).
have [eta [u [c [_ kappa_integral integrate_rate integrate_annulus balance]]]] :=
  @allard_radial_monotonicity_at_origin_mass R n 1 V r s is_V radon_variation r0 rs r_mass0.
pose rate t := allard_radial_variation_cumulative eta nu t/(t*mass t).
have rate_zero t : r <= t <= s -> rate t = 0.
  move=> /andP[rt ts].
  have zero_integral : is_measure_integral nu
      (real_total_integrand (fun x : X => @euclidean_inner_product R n (allard_radial_kappa V t x) (eta x))) 0%E.
    apply: (measure_almost_zero_integral measure_nu).
    apply: (measure_null_subset measure_nu _ variation_zero)=> x outside.
    change (~ partial_function_graph (real_total_integrand (fun y : X =>
      @euclidean_inner_product R n (allard_radial_kappa V t y) (eta y))) x 0%E) in outside.
    have nonzero : x <> 0.
      move=> eq; subst x; apply: outside.
      apply/real_total_integrand_graph; rewrite /allard_radial_kappa.
      by case: ifP=> _; rewrite ?scaler0 (bil0l (inner_bilinear IP)).
    have in_t : K (0:X) t x.
      apply: contrapT=> away; apply: outside; apply/real_total_integrand_graph.
      rewrite /allard_radial_kappa; case: ifP=> cond; first by exfalso; exact: away.
      by rewrite (bil0l (inner_bilinear IP)).
    by split; [exact: (le_trans in_t ts) | exact: nonzero].
  exact: (EFin_inj (measure_integral_unique (kappa_integral t (andb_true_intro (conj rt ts))) zero_integral)).
have s_inside : r <= s <= s by rewrite (ltW rs) lexx.
have u0 : u s = 0.
  have u_zero : is_measure_subset_integral leb `[r,s] (real_total_integrand rate) 0%E.
    apply: (subset_integral_almost_zero (@lebesgue_scalar_is_measure R)).
    apply: (measure_null_subset (@lebesgue_scalar_is_measure R) _ (measure_empty (@lebesgue_scalar_is_measure R))).
    move=> t [inside nonzero]; exfalso; apply: nonzero.
    have bounds : r <= t <= s by move: inside; rewrite set_itvcc.
    by apply/real_total_integrand_graph; rewrite rate_zero.
  exact: (EFin_inj (measure_integral_unique (integrate_rate s s_inside) u_zero)).
have c0 : 0 <= c.
  rewrite -lee_fin; apply: (total_integral_nonnegative (varifold_measure is_V) _ integrate_annulus)=> z.
  case: ifP=> // _.
  apply: mulr_ge0; last exact: sqr_ge0.
  apply: mulr_ge0; last exact: (ltW (real_exponential_positive (@RealExponential.laws R) _)).
  by rewrite invr_ge0 exprn_ge0 ?inner_norm_nonnegative.
have monotone : mass r/r <= mass s/s.
  rewrite [mass r/r]mulrC [mass s/s]mulrC.
  by move: c0; rewrite -balance !expr1 u0 (real_exponential_zero (@RealExponential.laws R)) mulr1 subr_ge0.
have inv_r0 : 0 <= r^-1 by rewrite invr_ge0 (ltW r0).
have reduced := le_trans (@ler_wpM2r R r^-1 inv_r0 _ _ (atom_le r (ltW r0))) monotone.
have rescaled : atom/r*s <= mass s.
  have h := @ler_wpM2r R s (ltW s0) _ _ reduced.
  by rewrite [mass s/s*s]divfK ?gt_eqF in h.
have product : atom*s <= mass s*r.
  have h := @ler_wpM2r R r (ltW r0) _ _ rescaled.
  by rewrite [atom/r*s*r]mulrAC divfK ?gt_eqF in h.
have calibrate : r*(mass s+1) = s*atom by rewrite /r divfK ?gt_eqF.
rewrite mulrDr mulr1 [s*atom]mulrC in calibrate.
by move: product; rewrite [mass s*r]mulrC -calibrate gerDl leNgt r0.
Qed.

Theorem allard_almgren_3_1_no_weight_atom (V : set GB -> \bar R) (a : X) (s : R) :
  is_varifold V -> is_radon_measure (total_first_variation V) -> 0 < s ->
  total_first_variation V (K a s `\` [set a]) = 0%E -> varifold_weight V [set a] = 0%E.
Proof.
move=> is_V radon_variation s0 variation_zero.
pose f := @allard_point_shift R n a.
pose W := @allard_centred_varifold R n 1 a V.
have atom_preimage : f @^-1` [set (0:X)] = [set a].
  apply/seteqP; split=> x.
  - change (x-a = 0 -> x=a).
    by move/eqP; rewrite subr_eq0=> /eqP.
  by change (x=a -> x-a=0); move=> ->; rewrite subrr.
have K_preimage : f @^-1` K (0:X) s = K a s.
  have fa : f a = 0 by rewrite /f /allard_point_shift subrr.
  apply/seteqP; split=> x;
    by rewrite /preimage /metric_closed_ball /mkset /= -fa (@allard_point_shift_distance R n a a x).
have variation_W : total_first_variation W (K (0:X) s `\` [set (0:X)]) = 0%E.
  have difference : f @^-1` (K (0:X) s `\` [set (0:X)]) =
      (f @^-1` K (0:X) s) `\` (f @^-1` [set (0:X)]) by [].
  by rewrite /W (@allard_centred_total_variation R n 1 a V is_V) /measure_pushforward -/f
    difference K_preimage atom_preimage.
have zero := @allard_almgren_3_1_no_weight_atom_at_origin W s
  (@allard_centred_varifold_is_varifold R n 1 a V is_V)
  (@allard_centred_total_variation_radon R n 1 a V is_V radon_variation) s0 variation_W.
by move: zero; rewrite /W (@allard_centred_varifold_weight R n 1 a V) /measure_pushforward -/f atom_preimage.
Qed.

End TwoBoundaryPointsNoAtom.
