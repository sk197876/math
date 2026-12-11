(** Federer (1969), 4.3.8 (2), p. 444: "whence we conclude (2)".
    The computation of p. 444 gives int_E s dL^n = int_E t dL^n for
    every Borel subset E of R^n, with s(y) = <H^m ^ xi, F, y>(psi) and
    t(y) = [(H^(m-n) restricted f^-1{y}) ^ zeta](psi); Federer leaves
    the conclusion s(y) = t(y) for L^n almost all y implicit.

    Proof detail supplied: it suffices to use the closed balls E =
    B(y,r) (Borel, with bounded Baire characteristic functions by
    2.2.15, p. 70); by 2.9.8, p. 155 (federer_2_9_8 with the centred
    closed ball relation, as in 4.3.1, p. 437, map_slice_ball_mean_limit)
    the ball means of an L^n summable function converge to it at L^n
    almost all points, so two summable functions with the same
    integrals over all closed balls agree L^n almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionUP
  ExtendedRealOrderTopology EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanBallVolume
  EuclideanClosedBallVolume MetricClosedBalls CharacteristicFunctionUP
  BaireFunctions ClosedCharacteristicBaire HomogeneousAnnulusPolar
  LocalAbsoluteIntegrability SummablePrimitiveDifferentiation
  MeasureDerivationContext CenteredBallRelations CoveringRelationLimits
  MeasureMeanFunction MeasureDifferentiation BallIntegralQuotientLimitUP
  CoveringBallIntegralQuotientLimit
  CurrentLipschitzLebesgueActionLebesguePoints MapSliceBallForm
  RealMetricBackground SlicePropertiesIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoBall.
Variable R:realType.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation chi y r:=(fun z:Y=>if pselect (ball y r z) then 1 else 0:R).

(** Source for [slice_rectifiable_two_ball_baire]: the characteristic
    function of the Borel set E = B(y,r) is a bounded real valued Baire
    function (2.2.15, p. 70), as needed for 4.3.2 (1), p. 438, in the
    proof of Federer 4.3.8 (2), p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_two_ball_baire (y:Y) (r:R):
  is_slice_bounded_baire_function (chi y r).
Proof.
split;last by exists 1;split=>// z;case:pselect=>hz;rewrite ?normr1 ?normr0.
pose c:=fun z:YT=>(if pselect (ball y r z) then 1 else 0:real_line_metric R).
have hChar:is_characteristic_function (ball y r) c.
  by constructor=>z hz;rewrite /c;case:pselect.
exact:(@closed_characteristic_baire R [the metricType R of YT] (ball y r)
  c (@metric_closed_ball_closed R [the metricType R of YT] y r) hChar).
Qed.

(** Source for [slice_rectifiable_two_ball_limit]: the ball means of
    an L^n summable function s converge to s(y) for L^n almost all y,
    Federer 2.9.8, p. 155, with 2.8.18, p. 151 (closed balls in R^n),
    used for "whence we conclude (2)", 4.3.8, p. 444.  Supporting
    lemma (as in map_slice_ball_mean_limit, 4.3.1, p. 437). *)
Lemma slice_rectifiable_two_ball_limit (s:Y->R) (a:R):
  is_measure_integral Leb (real_total_integrand s) a%:E->
  (forall (y:Y) (r:R),0<r->exists J:R,
    is_measure_subset_integral Leb (ball y r) (real_total_integrand s)
      J%:E)->
  measure_almost_everywhere Leb [set y|is_ball_integral_quotient_limit
    Leb (real_total_integrand s) y (s y)].
Proof.
move=>hs hInt.
pose g:=real_total_integrand s.
have hCtx:=@current_lipschitz_lebesgue_action_derivation_context R n.
have hLoc:=@summable_locally_absolutely_integrable R
  [the metricType R of YT] Leb hLeb g (ex_intro _ a hs).
have hMean:=@federer_2_9_8 R [the metricType R of YT] Leb
  (@centered_closed_ball_relation R [the metricType R of YT]) g hCtx hs.1
  hLoc.
have hAlpha:=(euclidean_unit_ball_volumeE R n).2.
apply:(measure_almost_everywhere_mono hLeb _ hMean)=>y [v [hv hgv]].
have hvE:v=(s y)%:E.
  by move:hgv;rewrite /g real_total_integrand_graph=>->.
rewrite hvE in hv.
apply:(@covering_ball_integral_quotient_limit R [the metricType R of YT]
  Leb g y _ _ (hInt y) hv)=>r hr.
exists (alpha*r^+n);split;first exact:map_slice_ball_volume (ltW hr).
by apply:mulr_gt0=>//;exact:exprn_gt0.
Qed.

(** Source for [slice_rectifiable_two_ball_unique]: "whence we
    conclude (2)", Federer 4.3.8, p. 444: two L^n summable functions
    with equal integrals over every closed ball (in particular over
    every Borel set E) agree L^n almost everywhere.  Supporting lemma
    (proof detail in the header). *)
Lemma slice_rectifiable_two_ball_unique (s t:Y->R) (a b:R):
  is_measure_integral Leb (real_total_integrand s) a%:E->
  is_measure_integral Leb (real_total_integrand t) b%:E->
  (forall (y:Y) (r:R),0<r->exists J:R,
    is_measure_integral Leb (real_total_integrand (fun z=>
      chi y r z*s z)) J%:E /\
    is_measure_integral Leb (real_total_integrand (fun z=>
      chi y r z*t z)) J%:E)->
  measure_almost_everywhere Leb [set y|s y=t y].
Proof.
move=>hs ht hB.
have hcut (u:Y->R) y r (J:R):
    is_measure_integral Leb (real_total_integrand (fun z=>
      chi y r z*u z)) J%:E->
    is_measure_subset_integral Leb (ball y r) (real_total_integrand u) J%:E.
  move=>hJ;apply/(pselect_cutoff_subset_integral _ _ _ _).1.
  suff->:(fun z=>if pselect (ball y r z) then u z else 0)=
    (fun z=>chi y r z*u z) by [].
  by apply:funext=>z;case:pselect=>hz;rewrite ?mul1r ?mul0r.
have hLs:=slice_rectifiable_two_ball_limit hs (fun y r hr=>
  let:ex_intro J hJ:=hB y r hr in ex_intro _ J (hcut _ _ _ _ hJ.1)).
have hLt:=slice_rectifiable_two_ball_limit ht (fun y r hr=>
  let:ex_intro J hJ:=hB y r hr in ex_intro _ J (hcut _ _ _ _ hJ.2)).
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hLs hLt))=>y [hy1 hy2] /=.
apply/eqP;rewrite -subr_eq0;apply/negPn/negP=>hne.
have he:0<`|s y-t y|/4 by rewrite divr_gt0// normr_gt0.
have[d1 [hd1 h1]]:=hy1 _ he.
have[d2 [hd2 h2]]:=hy2 _ he.
pose r:=Num.min d1 d2/2.
have hr:0<r by rewrite /r divr_gt0// lt_min hd1 hd2.
have hmin:Num.min d1 d2<=d1 /\ Num.min d1 d2<=d2.
  by split;rewrite ge_min lexx ?orbT.
have hr1:r<d1 by rewrite /r;lra.
have hr2:r<d2 by rewrite /r;lra.
have[J1 [m1 [hm1 [hm1p [hJ1 hq1]]]]]:=h1 r hr hr1.
have[J2 [m2 [hm2 [_ [hJ2 hq2]]]]]:=h2 r hr hr2.
have[J [hJs hJt]]:=hB y r hr.
have e1:J1=J by case:(measure_integral_unique hJ1 (hcut _ _ _ _ hJs)).
have e2:J2=J by case:(measure_integral_unique hJ2 (hcut _ _ _ _ hJt)).
have e3:m1=m2 by move:hm1;rewrite hm2=>-[].
rewrite e1 e3 in hq1;rewrite e2 in hq2.
move:hq1 hq2;rewrite !ltr_norml=>/andP[h1a h1b] /andP[h2a h2b].
have:`|s y-t y|<=`|s y-t y|/2.
  by rewrite ler_norml;apply/andP;split;lra.
have h0:0<`|s y-t y| by rewrite normr_gt0.
by move=>h;lra.
Qed.

End SliceRectifiableTwoBall.
