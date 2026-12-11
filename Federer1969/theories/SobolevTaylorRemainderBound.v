(** Federer (1969), 5.2.4, p. 538, the integrated scalar estimate
    of the Taylor remainder with its exact last coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  NormMetric RealNormUP RealMetricBackground RealPower AffineDilation
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureBasic MeasureRestriction
  RestrictedAlmostEverywhere MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic LebesgueScalarMeasure
  EuclideanLebesgueDimensions ProductMeasure PartialFunctionBasic
  ExtendedRealOrderTopology CountablyMeasurableUP MeasurableFunctionUP
  SobolevTaylorFubini SobolevTaylorWeight SobolevTaylorTimeIntegral SobolevSpatialMean.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RemainderBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation normX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation T := (real_line_metric R).
Local Notation B := (@sobolev_taylor_time_domain R).
Local Notation L1 := (@lebesgue_scalar_measure R).

Variables (b : X) (r M a : R).
Local Notation A := [set x : X | normX (x-b) < r].
Local Notation mu := (measure_restrict L A).
Local Notation nu := (measure_restrict L1 B).
Local Notation hm := (measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) A).
Local Notation hn := (measure_restrict_is_measure (lebesgue_scalar_is_measure R) B).
Variable g : X -> R.
Local Notation K := (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R)).
Local Notation F := (fun p : X*T =>
  k.+1%:R * K * ((1-p.2)^+k * g (@affine_dilation R (R_n R m) b (1-p.2) p.1))).
Local Notation G := (fun p : X*T => if pselect (B p.2) then F p else 0).
Variable rem : X -> R.

(** Source for [sobolev_taylor_remainder_bound]: the integrated remainder
    estimate in Federer 5.2.4, p. 538. Fubini, spatial dilation, Schwarz
    and the scalar power integral give N/(N-m/2) times the usual
    Taylor coefficient. *)
Lemma sobolev_taylor_remainder_bound :
  0 < r -> (m < k.+1+k.+1)%N -> 0 <= a -> L A = M%:E ->
  (forall r', measure_measurable L [set x : X | normX (x-b) < r']) ->
  is_measure_measurable_function L (real_total_integrand (fun x => (g x)^+2)) ->
  (forall x, 0 <= g x) ->
  (forall t : T, B t ->
    is_measure_measurable_function mu (partial_function_total
      (fun x : X => (g (@affine_dilation R (R_n R m) b (1-t) x)
        : real_norm_metric_space (scalar_absolute_value_norm R))))) ->
  is_measure_subset_integral L A (real_total_integrand (fun x => (g x)^+2)) (a^+2)%:E ->
  is_countably_measure_measurable_function (product_measure hm hn)
    (0 : extended_real_line R) (real_total_integrand G) ->
  (forall x : X, A x ->
    is_measure_integral nu (real_total_integrand (fun t => G (x,t))) (rem x)%:E) ->
  exists c : R, is_measure_integral mu (real_total_integrand rem) c%:E /\
    0 <= c <= (k.+1%:R / (k.+1%:R - m%:R / 2)) * (Num.sqrt M * K * a).
Proof.
move=> hr hm2 ha hM hA hMeas hg hSlices hIP hiG hVert.
pose d : R := k.+1%:R-m%:R/2.
pose C : R := k.+1%:R * (Num.sqrt M * K * a).
pose W (t : T) := C * real_power (1-t) (d-1).
have hd : 0 < d.
  have hDouble : (m%:R < k.+1%:R + k.+1%:R :> R) by rewrite -natrD ltr_nat.
  rewrite /d; lra.
have hK : 0 <= K by rewrite divr_ge0 ?exprn_ge0 ?sqrtr_ge0 ?ltW.
have hK' : 0 <= k.+1%:R * K := mulr_ge0 (ler0n R k.+1) hK.
have hNonneg (p : X*T) : 0 <= G p.
  case: (pselect (B p.2))=> [ht|hn]; last exact: lexx.
  have /andP [_ ht1] := ht.
  have hs : 0 <= 1-p.2 by rewrite subr_ge0; exact: ltW ht1.
  exact: mulr_ge0 hK' (mulr_ge0 (exprn_ge0 k hs) (hg _)).
have hVert' : measure_almost_everywhere mu [set x |
    is_measure_integral nu (real_total_integrand (fun t => G (x,t))) (rem x)%:E].
  apply/restricted_almost_everywhere_iff.
  apply: (@measure_almost_everywhere_mono R X L (euclidean_lebesgue_is_measure R m) setT _ _
    (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R m)))=> x _.
  exact: hVert x.
have hHoriz : measure_almost_everywhere nu [set t | exists u : \bar R,
    is_measure_integral mu (real_total_integrand (fun x => G (x,t))) u /\ (u <= (W t)%:E)%E].
  apply/restricted_almost_everywhere_iff.
  apply: (@measure_almost_everywhere_mono R T L1 (lebesgue_scalar_is_measure R) setT _ _
    (measure_almost_everywhere_true (lebesgue_scalar_is_measure R))) => t _ ht.
  have /andP [ht0 ht1] := ht.
  have hs0 : 0 < 1-t by rewrite subr_gt0.
  have hs1 : 1-t <= 1 by rewrite lerBlDr lerDl.
  have hs : 0 < 1-t <= 1 by rewrite hs0 hs1.
  have [J [hJ /andP [_ hJLe]]] := @sobolev_contracted_spatial_mean
    R m b r (1-t) M a g hr hs hM (hA r) (hA ((1-t)*r)) hMeas hg (hSlices t ht) hIP.
  pose w : R := k.+1%:R * K * (1-t)^+k.
  exists (w*J)%:E; split.
  - have hI := @real_total_integral_scale R X mu hm _ J w hJ.
    apply: (measure_integral_graph_equivalent _ hI)=> x z.
    have hReassociate :
        w * g (@affine_dilation R (R_n R m) b (1-t) x) = F (x,t).
      rewrite /w /=; ring.
    rewrite !real_total_integrand_graph hReassociate /=.
    case: (pselect (B t))=> [hBt|hNot]; first by [].
    exfalso; exact: hNot ht.
  - rewrite lee_fin.
    have hw : 0 <= w := mulr_ge0 hK' (exprn_ge0 k (ltW hs0)).
    have hBnd := ler_wpM2l hw hJLe.
    move: hBnd; rewrite (ger0_norm ha) /w /W /C.
    have hIdentity :
        k.+1%:R * K * (1-t)^+k *
          (Num.sqrt M * ((Num.sqrt ((1-t)^+m))^-1 * a)) =
          k.+1%:R * (Num.sqrt M * K * a) * real_power (1-t) (d-1).
      rewrite /d.
      have hExponent : (k.+1%:R - m%:R / 2 - 1 = k%:R - m%:R / 2 :> R).
        by rewrite -addn1 natrD; ring.
      rewrite hExponent -sobolev_taylor_scaled_weight //.
      ring.
    by rewrite hIdentity.
have hW := @sobolev_taylor_scaled_time_integral R d C hd.
have [c [hc hLe]] := @sobolev_taylor_remainder_fubini_bound R X T mu nu hm hn
  G rem W (C/d) hNonneg hiG hVert' hHoriz hW.
exists c; split=> //.
have hEquality : C/d = (k.+1%:R/d) * (Num.sqrt M * K * a).
  rewrite /C; ring.
by rewrite -/d -hEquality.
Qed.
End RemainderBound.
