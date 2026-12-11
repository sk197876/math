(** Federer (1969), 5.2.14, pp. 552–554: auxiliary statements for the
    proof. The differential of a difference of maps of class 1 on a
    smaller ball, the enlargement of the support ball of a test, the
    pointwise bound of 5.2.2, p. 533, for a field with a Hölder bound
    and a bounded square norm on a ball, the square norm of a
    difference of continuous fields on a ball, and the comparison of
    the square norm on a ball with the square norm on R^m. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerProductLaws
  InnerNorm InnerMetric InnerNormInequalities LinearBasis
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts HomSpaceNormTopology HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP NormDifferentialLocal
  NormDifferentialSubtraction NormClassOneUP NormRegularity
  NormClassZeroArithmetic
  NormRegularityOperations CoveringFamilyUP MetricClosedBalls
  CurrentMapDifferential MeasureUP MeasureRestriction MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic EuclideanLebesgueDimensions
  EuclideanBallVolume ExtendedPositivePower RealPower RealPowerHalfNatural
  RealPowerNaturalHausdorff EllipticL2
  EllipticL2SquaredIntegral EllipticHolderSquareBound
  EllipticWeakRestrictedData EllipticLocalMeasurability EllipticSystemForms
  EllipticTestExtension EllipticInwardBalls HolderConstant
  ClassOneWeakHarmonic BallL2Comparisons.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer5214Pointwise.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation nu b r := (measure_restrict mu (metric_open_ball b r)).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Variables (V : lmodType R) (P : V -> V -> R).
Hypothesis hP : is_inner_product P.
Local Notation NP := (inner_norm hP).
Local Notation Ht F :=
  (partial_function_total (fun x : T => (F x : inner_metric_space hP))).

(** Source for [elliptic_ball_root_volume]: Federer 2.7.16, p. 135,
    (alpha(m) d^m)^(1/2) = alpha(m)^(1/2) d^(m/2). *)
Lemma elliptic_ball_root_volume (d : R) : 0 < d ->
  Num.sqrt (alpha * d ^+ m) =
    Num.sqrt alpha * real_power d (m%:R / 2).
Proof.
move=> hd.
have ha : 0 <= alpha := ltW (euclidean_unit_ball_volumeE R m).2.
rewrite sqrtrM // real_power_half_natural //.
congr (_ * _).
rewrite -{1}(sqr_sqrtr (ltW hd)) -exprM mulnC exprM sqrtr_sqr.
by rewrite ger0_norm // exprn_ge0 // sqrtr_ge0.
Qed.

(** Source for [elliptic_ball_pointwise_bound]: Federer 5.2.2,
    p. 533, and 5.2.14, p. 552: if F has the Hölder bound h on a
    set S containing x and U(x,d), then
    |F(x)| <= alpha(m)^(-1/2) d^(-m/2) |F|_{x,d} + h d^delta. *)
Lemma elliptic_ball_pointwise_bound (S : set T) (F : X -> V) (x : T)
    (delta d L h : R) :
  0 < d -> 0 < delta -> S x -> metric_open_ball x d `<=` S ->
  is_holder_bound S (F : T -> inner_metric_space hP) delta h ->
  is_measure_measurable_function (nu x d) (Ht F) ->
  (elliptic_ball_l2_norm x d (Ht F) <= L%:E)%E ->
  NP (F x) <= L / Num.sqrt (alpha * d ^+ m) + h * real_power d delta.
Proof.
move=> hd hdelta hx hS hH hMeas hL.
have hn := measure_restrict_is_measure hm (metric_open_ball x d).
have hN0 := elliptic_l2_norm_nonnegative hn hMeas.
rewrite /elliptic_ball_l2_norm in hL.
case hl : (elliptic_l2_norm (nu x d) (Ht F)) hN0 hL=> [l| |]; last 2 first.
- by move=> _; rewrite leye_eq.
- by rewrite leeNy_eq.
rewrite !lee_fin=> hl0 hlL.
have hI := elliptic_total_l2_squared_integral hn hMeas.
rewrite hl /extended_positive_power (real_power_natural_exponent 2%N hl0)
  in hI.
have hav : 0 < alpha * d ^+ m :=
  mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m hd).
have hsq : 0 < Num.sqrt (alpha * d ^+ m) by rewrite sqrtr_gt0.
have hVol : nu x d (metric_open_ball x d) = (alpha * d ^+ m)%:E.
  by rewrite /measure_restrict setIid elliptic_open_ball_measure.
apply/ler_addgt0Pr=> e he.
have hL0 : 0 <= L := le_trans hl0 hlL.
pose t := L / Num.sqrt (alpha * d ^+ m) + e.
have ht : 0 < t by rewrite /t ltr_wpDl // divr_ge0 // ltW.
have hlt : ((l ^+ 2)%:E < (t ^+ 2)%:E * nu x d (metric_open_ball x d))%E.
  rewrite hVol -EFinM lte_fin.
  have hst : L < t * Num.sqrt (alpha * d ^+ m).
    by rewrite /t mulrDl divfK ?gt_eqF // ltrDl mulr_gt0.
  have hlt' : l < t * Num.sqrt (alpha * d ^+ m) := le_lt_trans hlL hst.
  have h2 : l ^+ 2 < (t * Num.sqrt (alpha * d ^+ m)) ^+ 2.
    have hts : 0 <= t * Num.sqrt (alpha * d ^+ m).
      by apply: mulr_ge0; exact: ltW.
    by rewrite ltr_pXn2r ?nnegrE.
  by rewrite exprMn sqr_sqrtr ?ltW // in h2.
have hB := @elliptic_holder_pointwise_square_bound R T V P hP (nu x d) hn S
  (metric_open_ball x d) F x delta h d t _ hx hS hdelta (ltW hd) ht
  (fun y hy => ltW hy) hH hI hlt.
by rewrite /t addrAC; exact: ltW.
Qed.

(** Source for [elliptic_ball_l2_from_class_zero]: Federer 5.2.3,
    pp. 536–537: a continuous field on an open set W is measurable
    for the restriction of L^m to a ball U(b,r) contained in W. *)
Lemma elliptic_ball_l2_from_class_zero (W : set X) (F : X -> V) (b : T)
    (r : R) :
  metric_open_ball b r `<=` W ->
  norm_class_zero (inner_norm hX) NP W F ->
  is_measure_measurable_function (nu b r) (Ht F).
Proof.
move=> hBW hF.
exact: (@elliptic_restricted_continuous_field_measurable R m V P hP W
  (metric_open_ball b r) F hBW hF).
Qed.

(** Source for [elliptic_whole_l2_from_class_zero]: Federer 5.2.3,
    pp. 536–537: a continuous field on R^m is L^m measurable. *)
Lemma elliptic_whole_l2_from_class_zero (F : X -> V) :
  norm_class_zero (inner_norm hX) NP setT F ->
  is_measure_measurable_function mu (Ht F).
Proof.
move=> hF.
have h := @elliptic_restricted_continuous_field_measurable R m V P hP setT
  setT F (fun _ _ => Logic.I) hF.
suff hE : measure_restrict mu setT = mu by rewrite hE in h.
by apply: funext=> A; rewrite /measure_restrict setTI.
Qed.

(** Source for [elliptic_ball_le_whole]: Federer 2.4.12,
    pp. 86–87, and 5.2.1, p. 532: |F|_{b,r} <= |F|, where |F| is
    the square norm with respect to L^m. *)
Lemma elliptic_ball_le_whole (F : X -> V) (b : T) (r a : R) :
  is_measure_measurable_function mu (Ht F) ->
  (elliptic_l2_norm mu (Ht F) <= a%:E)%E ->
  (elliptic_ball_l2_norm b r (Ht F) <= a%:E)%E.
Proof.
move=> hF ha.
have h0 := elliptic_l2_norm_nonnegative hm hF.
case hw : (elliptic_l2_norm mu (Ht F)) h0 ha=> [w| |]; last 2 first.
- by move=> _; rewrite leye_eq.
- by rewrite leeNy_eq.
rewrite lee_fin=> _ hwa.
have [w' [hw' [_ hw'w]]] := @elliptic_l2_restriction_finite R T V P hP mu hm
  (Ht F) (metric_open_ball b r) w (elliptic_open_ball_measurable b r) hF hw.
by rewrite /elliptic_ball_l2_norm hw' lee_fin (le_trans hw'w).
Qed.

(** Source for [elliptic_ball_l2_finite]: a square norm on a
    ball bounded by a real number is a real number. *)
Lemma elliptic_ball_l2_finite (F : X -> V) (b : T) (r L : R) :
  is_measure_measurable_function (nu b r) (Ht F) ->
  (elliptic_ball_l2_norm b r (Ht F) <= L%:E)%E ->
  exists l, elliptic_ball_l2_norm b r (Ht F) = l%:E /\ 0 <= l /\ l <= L.
Proof.
move=> hF hL.
have hn := measure_restrict_is_measure hm (metric_open_ball b r).
have h0 := elliptic_l2_norm_nonnegative hn hF.
rewrite /elliptic_ball_l2_norm in hL *.
case hl : (elliptic_l2_norm (nu b r) (Ht F)) h0 hL=> [l| |]; last 2 first.
- by move=> _; rewrite leye_eq.
- by rewrite leeNy_eq.
by rewrite !lee_fin=> h0 hL; exists l.
Qed.

(** Source for [elliptic_ball_l2_difference]: Federer 2.4.12,
    pp. 86–87, and 5.2.1, p. 532: if K = F - G on U(b,r), then
    |K|_{b,r} <= |F|_{b,r} + |G|_{b,r}, for continuous fields. *)
Lemma elliptic_ball_l2_difference n (u : 'I_n -> V) (hu : is_basis u)
    (W : set X) (F G K : X -> V) (b : T) (r a c : R) :
  (forall x, metric_open_ball b r x -> W x) ->
  (forall x, W x -> norm_domain_interior (inner_norm hX) W x) ->
  norm_class_zero (inner_norm hX) NP W F ->
  norm_class_zero (inner_norm hX) NP W G ->
  norm_class_zero (inner_norm hX) NP W K ->
  (forall x, metric_open_ball b r x -> K x = F x - G x) ->
  elliptic_ball_l2_norm b r (Ht F) = a%:E ->
  elliptic_ball_l2_norm b r (Ht G) = c%:E ->
  (elliptic_ball_l2_norm b r (Ht K) <= (a + c)%:E)%E.
Proof.
move=> hBW hW hF hG hK hKFG ha hc.
have hNP := inner_norm_real_norm hP.
have hG' := norm_class_zero_scale hNP (-1) hG.
have hFG := norm_class_zero_add hNP hF hG'.
have hmF := elliptic_ball_l2_from_class_zero hBW hF.
have hmG := elliptic_ball_l2_from_class_zero hBW hG.
have hmG' := elliptic_ball_l2_from_class_zero hBW hG'.
have hmFG := elliptic_ball_l2_from_class_zero hBW hFG.
have hmK := elliptic_ball_l2_from_class_zero hBW hK.
have hn := measure_restrict_is_measure hm (metric_open_ball b r).
have hc0 : 0 <= c.
  have h := elliptic_l2_norm_nonnegative hn hmG.
  by rewrite /elliptic_ball_l2_norm in hc; rewrite hc lee_fin in h.
have hD' : (elliptic_ball_l2_norm b r (Ht (fun x => (-1) *: G x)) <=
    (1 * c)%:E)%E.
  apply: (@elliptic_ball_l2_dominated R m V V P P hP hP _ G b r 1 c ler01
    hmG' hmG hc)=> x _.
  by rewrite scaleN1r inner_normN mul1r.
rewrite mul1r in hD'.
have [c' [hc' [_ hc'c]]] := elliptic_ball_l2_finite hmG' hD'.
have hS := @elliptic_ball_l2_add R m V P hP n u hu F
  (fun x => (-1) *: G x) b r a c' hmF hmG' hmFG ha hc'.
have [s [hs [_ hsac]]] := elliptic_ball_l2_finite hmFG hS.
have hDK := @elliptic_ball_l2_dominated R m V V P P hP hP K
  (fun x => F x + (-1) *: G x) b r 1 s ler01 hmK hmFG hs.
have hDK' : (elliptic_ball_l2_norm b r (Ht K) <= (1 * s)%:E)%E.
  by apply: hDK=> x hx; rewrite hKFG // scaleN1r mul1r.
apply: (le_trans hDK'); rewrite lee_fin mul1r.
exact: (le_trans hsac (lerD (lexx a) hc'c)).
Qed.
End Federer5214Pointwise.

Section Federer5214Maps.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation D := (@current_map_differential R m k).

(** Source for [elliptic_class_one_current_differential]: Federer
    3.1.11, p. 220, with Df as in 4.1.7, p. 359: a map of class 1
    on an open set W has the differential Df(x) at each x in W. *)
Lemma elliptic_class_one_current_differential (W : set X) (f : X -> Y) x :
  norm_class GX GY W f 1%N -> W x ->
  has_norm_differential NX NY W f x (D W f x).
Proof.
move=> hf hx.
have [L hL] := (@norm_class_firstP R X Y NX NY GX GY W f).1 hf.
have hActual := norm_class_one_differential hL hx.
by rewrite (current_map_differential_unique hActual).
Qed.

(** Source for [elliptic_difference_differential]: Federer 3.1.1,
    p. 209, the differential of (f - F)|V at x in V is
    Df(x) - DF(x), for open V contained in W. *)
Lemma elliptic_difference_differential (V W : set X) (f F : X -> Y) x :
  V `<=` W -> (forall y, V y -> norm_domain_interior NX V y) ->
  norm_class GX GY W f 1%N -> norm_class GX GY setT F 1%N -> V x ->
  D V (fun y => f y - F y) x = D W f x - D setT F x.
Proof.
move=> hVW hV hf hF hx.
apply: current_map_differential_unique.
apply: (@norm_differential_subtract R X Y NX NY GX GY).
- apply: (norm_differential_restrict (A:=W) hVW (hV x hx)).
  exact: elliptic_class_one_current_differential (hVW x hx).
- apply: (norm_differential_restrict (A:=setT) (fun _ _ => Logic.I)
    (hV x hx)).
  exact: elliptic_class_one_current_differential.
Qed.

(** Source for [elliptic_difference_class_one]: Federer 3.1.11,
    p. 220: (f - F)|V is of class 1 for open V contained in W. *)
Lemma elliptic_difference_class_one (V W : set X) (f F : X -> Y) :
  V `<=` W -> (forall y, V y -> norm_domain_interior NX V y) ->
  norm_class GX GY W f 1%N -> norm_class GX GY setT F 1%N ->
  norm_class GX GY V (fun y => f y - F y) 1%N.
Proof.
move=> hVW hV hf hF.
apply: norm_class_subtract.
- exact: (norm_class_open_restriction (fun y hy => hVW y hy) hV hf).
- exact: (norm_class_open_restriction (fun _ _ => Logic.I) hV hF).
Qed.

(** Source for [elliptic_test_enlarge]: Federer 4.1.1, p. 345,
    D(V, R^(n-m)) is contained in D(W, R^(n-m)) for open sets V
    contained in W. *)
Lemma elliptic_test_enlarge (V W : set X) (th : X -> Y) :
  V `<=` W -> (forall y, W y -> norm_domain_interior NX W y) ->
  is_elliptic_system_test V th -> is_elliptic_system_test W th.
Proof.
move=> hVW hW hTest.
have [hFull _] := elliptic_test_whole_extension hTest.
have [_ [K [hK [hKV hOff]]]] := hTest.
split.
  by move=> q; exact: (norm_class_open_restriction (fun _ _ => Logic.I)
    hW (hFull q)).
by exists K; split=> //; split=> //; exact: subset_trans hKV hVW.
Qed.
End Federer5214Maps.
