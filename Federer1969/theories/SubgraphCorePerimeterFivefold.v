(** Federer (1969), 4.5.4, p. 477. After the volume fractions
    have reached the common threshold t, disjoint ball selection
    gives the stated covering and summable radius estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology ring lra.
From Federer Require Import Hom EuclideanInnerProduct GrassmannAbbreviations
  InnerNorm InnerMetric NormMetric RealNormUP NormOpenDomainLaws
  HilbertFormCompactness MetricClosedBalls MetricDensities EuclideanBallVolume
  EuclideanLebesgueDimensions EuclideanMetricSeparability
  EuclideanOpenFivefoldCover DisjointBallCentersCountable
  MeasureUP MeasureBasic MeasureDisjointSupport RadonMeasureUP
  NonnegativeSum NonnegativeSumScale EuclideanCharacteristicCurrent
  CurrentBoundary CurrentIntegrationCriterion CurrentAmbientVariation
  CurrentMassSealed CurrentOpenAmbientVariationLaws RealPower
  RealPowerNaturalHausdorff SubgraphCoreRelativeBallGeometry
  SubgraphCoreBallVolumeRadius SubgraphCoreRelativeIsoperimetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCorePerimeterFivefold.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation n := k.+2.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R (R_n R n) NX x).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation Char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation B a r := ([set x : XT | NX (x-a) < r]).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation exponent := (m%:R / n%:R : R).
Local Notation sigma := (@subgraph_core_relative_isoperimetric_constant R k).

(** Source for [subgraph_core_perimeter_fivefold_constant]: the
    coefficient sigma [t alpha(n)]^((1-n) / n) 5^(n-1) in Federer
    4.5.4, p. 477. *)
Definition subgraph_core_perimeter_fivefold_constant (t : R) : R :=
  sigma * (5:R)^+m / real_power (t * alpha) exponent.

(** Source for [subgraph_core_perimeter_fivefold_constant_positive]:
    the coefficient in the covering bound of Federer 4.5.4, p. 477,
    is positive at every positive threshold. *)
Lemma subgraph_core_perimeter_fivefold_constant_positive t :
  0 < t -> 0 < subgraph_core_perimeter_fivefold_constant t.
Proof.
move=> ht; rewrite /subgraph_core_perimeter_fivefold_constant.
apply: divr_gt0.
- by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n
    ?subgraph_core_relative_isoperimetric_constant_positive.
apply: real_power_strictly_positive.
exact: mulr_gt0 ht (euclidean_unit_ball_volumeE R n).2.
Qed.

Variable P : set X.
Hypothesis hP : measure_measurable L P.
Local Notation T := (Char P hP).
Hypothesis hB : @is_integration_representable_current R h2 n m
  Full hFull (bd T).
Local Notation perimeter := (@current_ambient_variation R h2 n m (bd T) hB).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull (bd T)).
Variable t : R.
Hypotheses (ht : 0 < t) (htHalf : t < 1 / 2).
Local Notation C := (subgraph_core_perimeter_fivefold_constant t).

(** Source for [subgraph_core_perimeter_crossing_cost]: the estimate
    on each ball whose Lebesgue volume fraction equals t, immediately
    before the disjoint selection in Federer 4.5.4, p. 477. *)
Local Lemma subgraph_core_perimeter_crossing_cost (x : X) r :
  0 < r -> L (P `&` metric_closed_ball x r) = (t * (alpha * r^+n))%:E ->
  (((5 * r)^+m)%R%:E <= C%:E * perimeter (B x r))%E.
Proof.
move=> hr hFrac.
have hn : (0 < n)%N by [].
have hVol := @subgraph_core_norm_ball_volume R n x r hr.
have hOpen := @subgraph_core_restricted_radius_volume_open R n hn P x r hr.
have hClosed := @subgraph_core_restricted_radius_volume_actual R n hn P x r.
pose v := alpha * r^+n.
have hV : 0 < v := metric_ball_density_denominator_positive n hr.
have eA : L (B x r `&` P) = (t * v)%:E.
  by rewrite setIC hOpen -hClosed hFrac.
have eD : L (B x r `&` ~` P) = ((1-t) * v)%:E.
  have h := hP (B x r).
  rewrite hVol in h.
  change ((v%:E) = (L (B x r `&` P) + L (B x r `&` ~` P))%E) in h.
  rewrite eA in h.
  have hv : (t * v)%:E \is a fin_num by [].
  rewrite -[L _](addeK _ hv) (addeC _ ((t * v)%:E)) -h -EFinB.
  by congr (_%:E); ring.
have hOrder : t * v <= (1-t) * v.
  have eHalf : (1 / 2 + 1 / 2 : R) = 1 by field.
  have hLt := ltrD htHalf htHalf.
  rewrite eHalf in hLt.
  have h : t <= 1-t by rewrite lerBrDr; exact: ltW hLt.
  exact: (@ler_wpM2r R v (ltW hV) t (1-t) h).
have hOrderE : ((t * v)%:E <= ((1-t) * v)%:E)%E by rewrite lee_fin.
have hI := @federer_4_5_3 R h2 k P hP hB x r hr.
rewrite eA eD (min_idPl hOrderE) in hI.
pose b := fine (perimeter (B x r)).
have eB : perimeter (B x r) = b%:E :=
  @subgraph_core_relative_isoperimetric_perimeter_finite R h2 k P hP hB x r.
have hB0 : 0 <= b.
  rewrite -lee_fin -eB.
  exact: (@measure_nonnegative R XT perimeter
    (@current_ambient_variation_laws R h2 n m (bd T) hB).1 (B x r)).
have hAlpha : 0 < alpha := (euclidean_unit_ball_volumeE R n).2.
have hSigma := @subgraph_core_relative_isoperimetric_constant_positive R k.
have hExp : 0 < exponent by rewrite divr_gt0 ?ltr0n.
have hT : 0 <= t * v := mulr_ge0 (ltW ht) (ltW hV).
have hSB : 0 <= sigma * b := mulr_ge0 (ltW hSigma) hB0.
have eInv : exponent^-1 = (n%:R / m%:R : R) by rewrite invf_div.
have hCost : real_power (t * v) exponent <= sigma * b.
  by rewrite (@real_power_le_root R (t * v) (sigma * b) exponent hT hSB hExp)
    eInv.
pose rho := real_power (t * alpha) exponent.
have hRho : 0 < rho := @real_power_strictly_positive R (t * alpha) exponent
  (mulr_gt0 ht hAlpha).
have eR : real_power (r^+n) exponent = r^+m.
  rewrite -(@real_power_natural_exponent R r n (ltW hr)).
  rewrite real_power_positive_iterate ?ltr0n ?ltW //.
  have e : (n%:R : R) * exponent = m%:R.
    by rewrite (mulrC n%:R exponent) divfK ?pnatr_eq0.
  by rewrite e real_power_natural_exponent ?ltW.
have eCost : real_power (t * v) exponent = rho * r^+m.
  have e : t * v = (t * alpha) * r^+n by rewrite /v; ring.
  have hA0 : 0 <= t * alpha := mulr_ge0 (ltW ht) (ltW hAlpha).
  have hRn : 0 <= r^+n := @exprn_ge0 R n r (ltW hr).
  by rewrite e (@real_power_product R _ _ exponent hA0 hRn) eR.
rewrite eCost in hCost.
rewrite eB -EFinM lee_fin -(ler_pM2r hRho).
have e : C * b * rho = (5:R)^+m * (sigma * b).
  pose c := sigma * (5:R)^+m / rho.
  change ((c * b) * rho = (5:R)^+m * (sigma * b)).
  have eC : c * rho = sigma * (5:R)^+m by rewrite /c divfK ?gt_eqF.
  rewrite (mulrAC c b rho) eC.
  ring.
have eLeft : ((5 * r)^+m) * rho = (5:R)^+m * (rho * r^+m).
  rewrite exprMn; ring.
rewrite e eLeft.
have hFive : 0 <= (5:R)^+m by rewrite exprn_ge0 ?ler0n.
exact: (@ler_wpM2l R ((5:R)^+m) hFive _ _ hCost).
Qed.

(** Source for [subgraph_core_perimeter_fivefold_cover]: with radii
    taking the threshold value, the fivefold selection in 2.8.8
    and the sum of disjoint-ball perimeters prove the covering
    estimate of Federer 4.5.4, p. 477. *)
Theorem subgraph_core_perimeter_fivefold_cover (r : X -> R) :
  (forall x, P x -> 0 < r x) ->
  (exists Rmax : R, forall x, P x -> r x <= Rmax) ->
  (forall x, P x ->
    L (P `&` metric_closed_ball x (r x)) = (t * (alpha * (r x)^+n))%:E) ->
  exists S : set X, countable S /\ S `<=` P /\
    P `<=` \bigcup_(x in S) metric_closed_ball x (5 * r x) /\
    (nonnegative_sum S (fun x => ((5 * r x)^+m)%R%:E) <= C%:E * M)%E.
Proof.
move=> hPos hBound hFrac.
have [S [hSP [hDis hCover]]] :=
  @euclidean_positive_radius_open_fivefold_cover R m P r hPos hBound.
have hSPos x : S x -> 0 < r x := fun hx => hPos x (hSP x hx).
have hCount := @separable_disjoint_ball_centers_countable R X S r
  (@euclidean_metric_separable R n) hSPos hDis.
exists S; split; first exact: hCount.
split; first exact: hSP.
split.
- move=> x hx; have [y hy hz] := hCover x hx.
  by exists y=> //; exact: ltW hz.
have hLocal x : S x ->
    (((5 * r x)^+m)%R%:E <= C%:E * perimeter (B x (r x)))%E.
  move=> hx; exact: subgraph_core_perimeter_crossing_cost (hSPos x hx)
    (hFrac x (hSP x hx)).
apply: le_trans (nonnegative_sum_mono hLocal) _.
have hC : 0 <= C := ltW (subgraph_core_perimeter_fivefold_constant_positive ht).
have [hM hR] := @current_ambient_variation_laws R h2 n m (bd T) hB.
have hPerNonnegative x : S x -> (0 <= perimeter (B x (r x)))%E.
  move=> _.
  exact: (@measure_nonnegative R XT perimeter hM (B x (r x))).
rewrite (@nonnegative_sum_scale R X S (fun x => perimeter (B x (r x)))
  C hC hPerNonnegative).
apply: lee_wpmul2l; first by rewrite lee_fin.
have hDisOpen x y : S x -> S y -> x <> y -> B x (r x) `&` B y (r y) = set0.
  move=> hx hy hne.
  apply / seteqP; split=> z; last by [].
  move=> [hzx hzy].
  have hClosed (w : X) q : B w q `<=` metric_closed_ball w q.
    move=> p hp; rewrite /metric_closed_ball /= inner_metric_distanceE
      (@real_seminorm_subtract R (R_n R n) NX hNX.1 w p).
    exact: ltW hp.
  have hZ : (metric_closed_ball x (r x) `&` metric_closed_ball y (r y)) z.
    exact: (conj (hClosed x (r x) z hzx) (hClosed y (r y) z hzy)).
  by rewrite (hDis x y hx hy hne) in hZ.
have eTotal : perimeter setT = M.
  have h := @current_open_ambient_variation_total R h2 n m Full hFull (bd T) hB.
  by rewrite current_open_ambient_variation_actual in h.
rewrite -eTotal.
apply: (@measure_disjoint_sum_bound R XT X perimeter hM setT S
  (fun x => B x (r x))).
- by move=> x _; apply: subsetT.
- move=> x _.
  exact: (@radon_open_measurable R XT perimeter hR (B x (r x))
    (@subgraph_core_norm_ball_open R n x (r x))).
exact: hDisOpen.
Qed.

End SubgraphCorePerimeterFivefold.
