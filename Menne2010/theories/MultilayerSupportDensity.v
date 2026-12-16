(** Menne (2010), proof of Lemma 3.6, p. 381. Apply Lemma 3.4
    at each centre in the support and at every sufficiently small
    radius. The resulting lower density bound permits the finite
    centre set to be reduced to at most Q points. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureSupport MeasureSupportUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP MeasurePushforward EuclideanBallVolume
  MetricDensities PositiveRadiusLimits ExtendedRealBounds ExtendedPositivePower RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardRectifiableStructure AllardIntegralDensity AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction AllardAmbientOpenRestriction
  AllardFirstVariationFunctional AllardLocalFirstVariation AllardLocalIntegralDensity.
From Menne2010 Require Import MultilayerStatements DensityLowerBoundStatement
  DensityLowerBoundPrerequisite Menne2009IsoperimetricStatement Menne2009Remark24 QuasiMonotonicityVariationBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerSupportDensity.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation B a t := (@metric_open_ball R X a t).
Local Notation K a t := (@metric_closed_ball R X a t).
Local Notation exponent := (1-k.+1%:R^-1).

Lemma menne_integral_density_at_least_one (V : set GB -> \bar R) :
  is_integral_varifold V -> measure_almost_everywhere (varifold_weight V)
    [set x | exists2 c, partial_function_graph (metric_density k.+1 (varifold_weight V)) x c & (1 <= c)%E].
Proof.
move=> integral_V.
have measure_mu := (allard_3_1 integral_V.1).1.
have h1 := allard_3_5_1_c_only_if integral_V.
have h2 := allard_3_5_1_a_only_if (integral_varifold_rectifiable integral_V).
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and measure_mu h1 h2)).
move=> x [[j density_j] [[b [b0 density_b]] _]].
have equal := partial_function_single_valued density_j density_b.
exists (j%:R)%:E; first exact: density_j.
change (((1:R)%:E <= (j%:R)%:E)%E).
rewrite lee_fin ler1n.
by move: b0; rewrite -(EFin_inj equal) ltr0n.
Qed.

Theorem menne_3_6_support_density (d : R) :
  0 < d -> exists epsilon : R, 0 < epsilon /\
    forall (V : set GB -> \bar R) (a : X) (r : R),
    let mu := varifold_weight V in
    let variation := @total_first_variation R n k.+1 V in
    is_integral_varifold V -> (V setT < +oo)%E -> 0 < r -> measure_support mu a ->
    (forall p, 0 < p < r ->
      (variation (K a p) <= epsilon%:E * extended_positive_power (mu (K a p)) exponent)%E) ->
    ((1-d)%:E <= lower_metric_density k.+1 mu a)%E.
Proof.
move=> d0.
pose gamma := menne_3_3_gamma R k.+1.
have [gamma0 isoper _ _] := @menne_3_3_gamma_properties R k.+1 (ltn0Sn k).
have [eta [eta0 density_lower]] := @menne_3_4 R l k.+1 gamma d (ltn0Sn k) gamma0 (isoper l) d0.
pose threshold := (2*gamma)^-1.
have threshold0 : 0 < threshold by rewrite /threshold invr_gt0 mulr_gt0 ?ltr0n.
pose epsilon := Num.min eta threshold.
exists epsilon; split; first by rewrite /epsilon lt_min eta0 threshold0.
move=> V a r mu variation integral_V finite_V r0 in_support small.
have epsilon_eta : epsilon <= eta by rewrite /epsilon ge_min lexx.
have epsilon_threshold : epsilon <= threshold by rewrite /epsilon ge_min lexx orbT.
have epsilon0 : 0 < epsilon by rewrite /epsilon lt_min eta0 threshold0.
have is_V := integral_V.1.
have [measure_mu radon_mu] := allard_3_1 is_V.
have density_V := menne_integral_density_at_least_one integral_V.
have mass_on_open t : 0 < t < r -> (((1-d)*omega*t^+k.+1)%:E <= mu (B a t))%E.
  move=> /andP[t0 tr].
  pose O := B a t.
  have open_O := @metric_open_ball_open R X a t.
  pose W := @allard_ambient_open_restrict R n k.+1 O V.
  pose nu := local_varifold_weight W.
  pose eta_W := @allard_local_total_first_variation R n k.+1 O W.
  have integral_W := allard_ambient_open_restrict_integral open_O integral_V.
  have weight_W A : nu A = mu (A `&` O).
    by rewrite /nu /local_varifold_weight /mu !varifold_weightE /W allard_ambient_open_restrict_ambient.
  have weight_inside A : A `<=` O -> nu A = mu A.
    by move=> inside; rewrite weight_W (setIidl inside).
  have support_W : measure_support nu a.
    apply: (measure_support_neighborhood_law (measure_support_specification nu) a).2=> G open_G a_G zero_G.
    apply: (measure_support_neighborhood_law (measure_support_specification mu) a).1 in_support
      (G `&` O) (openI open_G open_O) _ _.
    - by split=> //; rewrite /O /metric_open_ball /mkset mdistxx.
    - by rewrite -weight_W.
  have density_W : measure_almost_everywhere_on nu O
      [set x | exists2 c, partial_function_graph (metric_density k.+1 nu) x c & (1 <= c)%E].
    rewrite /measure_almost_everywhere_on weight_W.
    apply: (@measure_null_subset R X mu measure_mu _ _ _ density_V)=> x [[Ox bad] _].
    move=> [c graph_c c1]; apply: bad; exists c=> //.
    exact: ((@allard_density_local_agreement R X k.+1 nu mu O x open_O Ox weight_inside c).2 graph_c).
  have small_closed p : 0 < p < t ->
      (eta_W (K a p) <= epsilon%:E * extended_positive_power (nu (K a p)) exponent)%E.
    move=> /andP[p0 pt].
    have inside : K a p `<=` O by move=> x near; exact: le_lt_trans near pt.
    rewrite weight_inside //.
    apply: le_trans (@allard_ambient_open_restrict_variation_le R n k.+1 O V (K a p) open_O is_V) _.
    by apply: small; rewrite p0 (lt_trans pt tr).
  have nu_finite : (nu O < +oo)%E.
    rewrite weight_inside // /mu varifold_weightE.
    exact: le_lt_trans (@measure_mono R GB V (varifold_measure is_V) _ _ (subsetT _)) finite_V.
  have nu_measure := local_varifold_weight_is_measure integral_W.1.
  have nu_num : nu O \is a fin_num by rewrite ge0_fin_numE ?measure_nonnegative.
  have mass0 : 0 <= fine (nu O) := fine_ge0 (@measure_nonnegative R X nu nu_measure O).
  have total_variation := @menne_3_9_ball_variation_bound R k l a t W epsilon (fine (nu O))
    t0 integral_W.1 (ltW epsilon0) mass0 (ltac:(by rewrite fineK)) small_closed.
  have local_variation : menne_locally_bounded_variation W.
    move=> A _ inside.
    exact: le_lt_trans (measure_mono (allard_local_total_first_variation_is_measure integral_W.1) inside)
      (le_lt_trans total_variation (ltry _)).
  have improve A h : epsilon <= h -> (epsilon%:E * extended_positive_power (nu A) exponent <=
      h%:E * extended_positive_power (nu A) exponent)%E.
    move=> weaker; apply: lee_wpmul2r; last by rewrite lee_fin.
    exact: extended_positive_power_nonnegative.
  have radial p ok := le_trans (small_closed p ok) (improve (K a p) threshold epsilon_threshold).
  have small_total : (eta_W O <= eta%:E * extended_positive_power (nu O) exponent)%E.
    apply: le_trans total_variation _.
    rewrite -(fineK nu_num) /= -EFinM lee_fin.
    exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ epsilon_eta).
  have local_mass := @density_lower a t W t0 (local_integral_varifold_rectifiable integral_W) local_variation
    density_W support_W radial small_total.
  change (is_true ((((1-d)*omega*t^+k.+1)%:E <= nu O)%E)) in local_mass.
  have self : O `<=` O by [].
  have equal : nu O = mu O := weight_inside O self.
  exact (eq_ind _ (fun value => is_true ((((1-d)*omega*t^+k.+1)%:E <= value)%E))
    local_mass _ equal).
rewrite /lower_metric_density.
apply: le_trans _ (@positive_radius_lower_ge_level R (metric_ball_density k.+1 mu a) r r0).
apply: extended_real_inf_greatest=> _ [p [/andP[p0 pr] ->]].
have bound := mass_on_open p (andb_true_intro (conj p0 pr)).
have closed_bound := le_trans bound (@measure_mono R X mu measure_mu _ _ (fun x near => ltW near)).
have denom := @metric_ball_density_denominator_positive R k.+1 p p0.
by rewrite /metric_ball_density inver (gt_eqF denom) lee_pdivlMr // -EFinM mulrA.
Qed.

End MultilayerSupportDensity.
