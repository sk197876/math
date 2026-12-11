(** Federer (1969), 4.5.3, p. 476. The relative isoperimetric
    inequality for a measurable set in an open Euclidean ball.
    Short translations between its two phases give the exact
    exponent by integrating only displacements comparable to
    the nth root of the smaller phase volume. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdditiveGroup InnerNorm InnerMetric NormMetric NormOpenDomainLaws
  NormLinearDomainLaws HilbertFormCompactness MetricDensities
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  EuclideanBallVolume EuclideanDistributionMeasureContext
  EuclideanNormClosedBalls MetricClosedBalls MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure MeasurePushforward RadonMeasureUP
  EuclideanCharacteristicCurrent CurrentBoundary CurrentIntegrationCriterion
  CurrentAmbientVariation RealPower RealPowerNaturalHausdorff RealPowerSuccessor
  SubgraphCoreTranslationFubini SubgraphCoreRelativeBallGeometry
  SubgraphCoreLensOverlap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreRelativeIsoperimetric.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation n := k.+2.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation Char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation B a r := ([set x : XT | NX (x-a) < r]).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation exponent := (m%:R / n%:R : R).

(** Source for [subgraph_core_relative_isoperimetric_constant]:
    a finite positive dimension-dependent constant as permitted
    in Federer 4.5.3, p. 476. *)
Definition subgraph_core_relative_isoperimetric_constant : R :=
  (2:R)^+(n.+2) * real_power (2 / alpha) ((n%:R)^-1).
Local Notation sigma := subgraph_core_relative_isoperimetric_constant.

(** Source for [subgraph_core_relative_isoperimetric_constant_positive]:
    the constant in Federer 4.5.3, p. 476, is strictly positive. *)
Lemma subgraph_core_relative_isoperimetric_constant_positive : 0 < sigma.
Proof.
apply: mulr_gt0; first by rewrite exprn_gt0 ?ltr0n.
apply: real_power_strictly_positive.
by rewrite divr_gt0 ?ltr0n //; exact: (euclidean_unit_ball_volumeE R n).2.
Qed.

Variable E : set X.
Hypothesis hE : measure_measurable L E.
Local Notation T := (Char E hE).
Hypothesis hB : @is_integration_representable_current R h2 n m
  Full hFull (bd T).
Local Notation perimeter := (@current_ambient_variation R h2 n m (bd T) hB).
Variable a : X.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation W := (B a r).
Local Notation b := (fine (perimeter W)).

(** Source for [subgraph_core_relative_isoperimetric_perimeter_finite]:
    the Radon perimeter is finite on a bounded ball, by 2.2.5,
    p. 62, and the compact ball used in 4.5.3, p. 476. *)
Lemma subgraph_core_relative_isoperimetric_perimeter_finite :
  perimeter W = b%:E.
Proof.
have [hM hR] := @current_ambient_variation_laws R h2 n m (bd T) hB.
have hK := @euclidean_norm_closed_ball_compact R n a r.
have h := radon_compact_finite hR hK.
have hW : W `<=` @metric_closed_ball R XT a r.
  rewrite euclidean_norm_closed_ballE; by move=> x hx; exact: ltW hx.
apply / esym / fineK.
by rewrite (ge0_fin_numE (measure_nonnegative hM _))
  (le_lt_trans (measure_mono hM hW) h).
Qed.

(** Source for [subgraph_core_small_phase_perimeter]: the overlap
    argument in the proof of 4.5.3, p. 476. For each point in the
    smaller phase, a ball of volume twice that phase fits inside
    the original ball and within distance s of the starting point. *)
Local Lemma subgraph_core_small_phase_perimeter (A D : set X) (p : R) :
  0 < p -> is_true ((2 : R) * p <= alpha * r^+n) ->
  measure_measurable L A -> measure_measurable L D -> L A = p%:E ->
  A `<=` W -> W `<=` A `|` D ->
  (forall z s, 0 < s -> NX z <= s ->
    (L [set x | A x /\ D (x+z)%R] <= s%:E * perimeter W)%E) ->
  real_power p exponent <= sigma * b.
Proof.
move=> hp hpW hA hD eA hAW hCover hOverlap.
have hAlpha : 0 < alpha := (euclidean_unit_ball_volumeE R n).2.
have hN : (0 < n%:R :> R) by rewrite ltr0n.
have hNinv : (0 < (n%:R)^-1 :> R) by rewrite invr_gt0.
pose d := real_power ((2 * p / alpha)%R) ((n%:R)^-1).
have hMass : 0 < (2 * p / alpha)%R by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
have hd : 0 < d := @real_power_strictly_positive R (2 * p / alpha)
  ((n%:R)^-1) hMass.
have eDp : d^+n = (2 * p / alpha)%R.
  rewrite -(@real_power_natural_exponent R d n (ltW hd)).
  have h := @real_power_root_cancel R (2 * p / alpha) ((n%:R)^-1)
    (ltW hMass) hNinv.
  by rewrite invrK in h.
have eD : alpha * d^+n = 2 * p.
  by rewrite eDp mulrC divfK ?gt_eqF.
have hDr : d <= r.
  rewrite -(@real_power_order_embedding R d r n%:R (ltW hd) (ltW hr) hN).
  rewrite (@real_power_natural_exponent R d n (ltW hd))
    (@real_power_natural_exponent R r n (ltW hr)) eDp ler_pdivrMr //.
  by rewrite (mulrC (r^+n) alpha).
pose s := d+d.
have hs : 0 < s := addr_gt0 hd hd.
pose K := B (0:X) s.
have hK := @euclidean_distribution_measure_open R n K
  (@subgraph_core_norm_ball_open R n 0 s).
have eS : s = 2 * d by rewrite /s; ring.
have eK : L K = ((2:R)^+n * (2 * p))%:E.
  rewrite (@subgraph_core_norm_ball_volume R n 0 s hs) eS exprMn.
  by rewrite mulrCA eD.
have hVertical x : A x -> (p%:E <= L [set z | K z /\ D (x+z)%R])%E.
  move=> hx.
  have [c hInside] := @subgraph_core_open_ball_intersection_inner_ball R n
    a x r d hd hDr (hAW x hx).
  have eMass := @subgraph_core_norm_ball_volume R n c d hd.
  rewrite eD in eMass.
  have hTwo : B c d `<=` A `|` (D `&` B x s).
    move=> y hy.
    have [hW hX] := hInside y hy.
    have [hY|hY] := hCover y hW; [by left|by right; split].
  have hLower := @measure_binary_cover R _ L hm _ _ _ hTwo.
  have eP : 2 * p = p+p by ring.
  rewrite eMass eA eP EFinD leeD2lE // in hLower.
  have eDiff z : (x+z)-x = z by rewrite (addrC x z) addrK.
  have e : [set z | K z /\ D (x+z)] =
      (@euclidean_translation R n x) @^-1` (D `&` B x s).
    apply/seteqP; split=> z.
    - change ((NX (z-0) < s /\ D (x+z)) ->
        (D (x+z) /\ NX ((x+z)-x) < s)).
      by rewrite subr0 eDiff; move=> [hZ hP]; split.
    change ((D (x+z) /\ NX ((x+z)-x) < s) ->
      (NX (z-0) < s /\ D (x+z))).
    by rewrite subr0 eDiff; move=> [hP hZ]; split.
  rewrite e.
  change (p%:E <=
    measure_pushforward (euclidean_translation x) L (D `&` B x s))%E.
  by rewrite euclidean_lebesgue_translation_pushforward.
have hHorizontal z : K z ->
    (L [set x | A x /\ D (x+z)%R] <= (s * b)%:E)%E.
  move=> hz.
  change (is_true (NX (z-0) < s)) in hz.
  have hz' : NX z < s by rewrite subr0 in hz.
  have h := hOverlap z s hs (ltW hz').
  by rewrite subgraph_core_relative_isoperimetric_perimeter_finite -EFinM in h.
have h := @subgraph_core_translation_fubini_window_bound R n A D K p p
  ((2:R)^+n * (2 * p)) (s * b) hA hD hK eA eK hVertical hHorizontal.
rewrite eA eK -!EFinM lee_fin in h.
have eMul : (s * b) * ((2:R)^+n * (2 * p)) = (((2:R)^+(n.+2)) * d * b) * p.
  rewrite eS !exprS.
  ring.
rewrite eMul in h.
have hMain : p <= ((2:R)^+(n.+2)) * d * b.
  by rewrite -(ler_pM2r hp).
pose u := real_power p ((n%:R)^-1).
have hu : 0 < u := @real_power_strictly_positive R p ((n%:R)^-1) hp.
have eRoot : d = real_power (2 / alpha) ((n%:R)^-1) * u.
  have hQ : 0 <= 2 / alpha by rewrite divr_ge0 ?ler0n ?ltW.
  rewrite /d /u -(@real_power_product R (2 / alpha) p ((n%:R)^-1) hQ (ltW hp)).
  congr (real_power _ _); by field; rewrite gt_eqF.
have ePow : real_power p exponent * u = p.
  rewrite /u -real_power_add_exponents_positive //.
  have e : exponent + (n%:R)^-1 = 1.
    have hNZ : (n%:R : R) != 0 by rewrite (gt_eqF hN).
    have eN : (m%:R + 1 : R) = n%:R by rewrite natr1.
    have eSum : exponent + (n%:R)^-1 = (m%:R+1)*(n%:R)^-1.
      by rewrite mulrDl mul1r.
    by rewrite eSum eN mulfV.
  by rewrite e real_power_one_exponent ?ltW.
rewrite -(ler_pM2r hu) ePow.
have e : (sigma * b) * u = ((2:R)^+(n.+2)) * d * b.
  rewrite /subgraph_core_relative_isoperimetric_constant eRoot; ring.
by rewrite e.
Qed.

(** Source for [federer_4_5_3]: the relative isoperimetric inequality
    for every positive-radius open Euclidean ball in dimension n>1,
    Federer 4.5.3, p. 476. The two volumes and the perimeter are those
    of the original set and characteristic current. *)
Theorem federer_4_5_3 :
  fine (mine (L (W `&` E)) (L (W `&` ~` E))) <=
    real_power (sigma * b) (n%:R / m%:R).
Proof.
pose A := W `&` E.
pose D := W `&` ~` E.
pose u := fine (L A).
pose v := fine (L D).
pose p := Num.min u v.
have hV := @subgraph_core_norm_ball_volume R n a r hr.
have hOpen := @subgraph_core_norm_ball_open R n a r.
have hConv := @norm_open_ball_convex R X NX hNX a r.
have hW := @euclidean_distribution_measure_open R n W hOpen.
have hA := measure_measurable_intersection hm hW hE.
have hD := measure_measurable_intersection hm hW
  (measure_measurable_complement hE).
have hMass (J : set X) : J `<=` W -> L J = (fine (L J))%:E.
  move=> hJ; apply / esym / fineK.
  have hSmall := measure_mono hm hJ.
  rewrite hV in hSmall.
  by rewrite (ge0_fin_numE (measure_nonnegative hm _))
    (le_lt_trans hSmall (ltry _)).
have hAW : A `<=` W := fun x hx => hx.1.
have hDW : D `<=` W := fun x hx => hx.1.
have eA : L A = u%:E := hMass A hAW.
have eD : L D = v%:E := hMass D hDW.
have hu : 0 <= u.
  rewrite -lee_fin -eA; exact: (@measure_nonnegative R _ L hm A).
have hv : 0 <= v.
  rewrite -lee_fin -eD; exact: (@measure_nonnegative R _ L hm D).
have hp : 0 <= p by rewrite /p le_min hu hv.
have hPleft : p <= u by rewrite /p ge_min lexx.
have hPright : p <= v by rewrite /p ge_min lexx orbT.
have eTotal : alpha * r^+n = u+v.
  apply: (@EFin_inj R); rewrite EFinD -eA -eD -hV.
  exact: (hE W).
have hpW : 2 * p <= alpha * r^+n.
  have eP : 2 * p = p+p by ring.
  by rewrite eP eTotal; exact: lerD hPleft hPright.
have hCover : W `<=` A `|` D.
  by move=> x hx; case: (pselect (E x)) => he; [left|right]; split.
have hCover' : W `<=` D `|` A by rewrite setUC.
have hPer : 0 <= b.
  rewrite -lee_fin -subgraph_core_relative_isoperimetric_perimeter_finite.
  exact: (@measure_nonnegative R XT perimeter
    (@current_ambient_variation_laws R h2 n m (bd T) hB).1 W).
have hExp : 0 < exponent by rewrite divr_gt0 ?ltr0n.
have hS : 0 <= sigma * b := mulr_ge0
  (ltW subgraph_core_relative_isoperimetric_constant_positive) hPer.
have hIneq : real_power p exponent <= sigma * b.
  case: (ltP 0 p) => hP; last first.
    have eP : p = 0 by apply / eqP; rewrite eq_le hP hp.
    by rewrite eP real_power_zero_base ?gt_eqF.
  have hSlice z s hs hz := @subgraph_core_convex_translation_overlap R h2 m
    E hE hB W z s hOpen hConv hs hz.
  have hAD z s : 0 < s -> NX z <= s ->
      (L [set x | A x /\ D (x+z)%R] <= s%:E * perimeter W)%E.
    move=> hs hz; apply: (le_trans _ (hSlice z s hs hz)).
    apply: (measure_mono hm) => x [[hx he] [hy hne]].
    by split=> //; split=> //; left.
  have hDA z s : 0 < s -> NX z <= s ->
      (L [set x | D x /\ A (x+z)%R] <= s%:E * perimeter W)%E.
    move=> hs hz; apply: (le_trans _ (hSlice z s hs hz)).
    apply: (measure_mono hm) => x [[hx hne] [hy he]].
    by split=> //; split=> //; right.
  case: (leP u v) => hChoice.
  - have hEq : L A = p%:E by rewrite eA /p (min_idPl hChoice).
    exact: (@subgraph_core_small_phase_perimeter A D p hP hpW hA hD hEq
      hAW hCover hAD).
  have hEq : L D = p%:E by rewrite eD /p (min_idPr (ltW hChoice)).
  exact: (@subgraph_core_small_phase_perimeter D A p hP hpW hD hA hEq
    hDW hCover' hDA).
have eInv : exponent^-1 = (n%:R / m%:R : R) by rewrite invf_div.
have hResult := hIneq.
rewrite (@real_power_le_root R p (sigma * b) exponent hp hS hExp)
  eInv in hResult.
change (fine (mine (L A) (L D)) <= real_power (sigma * b) (n%:R / m%:R)).
rewrite eA eD.
have eMin : mine (u%:E) (v%:E) = p%:E.
  case: (leP u v) => hChoice.
  - have hChoiceE : (u%:E <= v%:E)%E by rewrite lee_fin.
    by rewrite (min_idPl hChoiceE) /p (min_idPl hChoice).
  have hChoiceE : (v%:E <= u%:E)%E by rewrite lee_fin ltW.
  by rewrite (min_idPr hChoiceE) /p (min_idPr (ltW hChoice)).
by rewrite eMin.
Qed.

End SubgraphCoreRelativeIsoperimetric.
