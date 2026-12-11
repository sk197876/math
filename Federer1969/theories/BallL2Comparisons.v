(** Federer (1969), 5.2.1, p. 532, and 2.4.12, pp. 86–87, as used in
    5.2.14, pp. 552–554: comparisons of the square norms |f|_{b,r}.
    Pointwise domination gives domination of the norms, the norm
    increases with the ball, a field bounded by c on U(b,r) has norm
    at most c alpha(m)^(1/2) r^(m/2), and the norm satisfies the
    triangle inequality for fields with finite norms. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities ScalarInnerProduct LinearBasis RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormClassZeroArithmetic NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume CoveringFamilyUP MetricClosedBalls MeasureUP
  MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral RestrictedIntegralIdentity RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureFiniteCharacteristicIntegral
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP
  ExtendedPositivePower
  ExtendedPositivePowerOrder RealPower EllipticL2 EllipticL2SquaredIntegral
  EllipticL2Domination EllipticL2PairingBound EllipticPairingGraphs
  EllipticWeakRestrictedData EllipticLocalMeasurability ClassOneWeakHarmonic
  RealPowerHalfNatural RealPowerNaturalHausdorff HilbertFormCompactness
  Bilinear InnerProductLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BallL2Comparisons.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation nu b r := (measure_restrict mu (metric_open_ball b r)).
Local Notation Ht hB F :=
  (partial_function_total (fun x : T => (F x : inner_metric_space hB))).

Variables (V W : lmodType R) (P : V -> V -> R) (Q : W -> W -> R).
Hypotheses (hP : is_inner_product P) (hQ : is_inner_product Q).
Local Notation NP := (inner_norm hP).
Local Notation NQ := (inner_norm hQ).

(** Source for [elliptic_ball_l2_dominated]: Federer 2.4.12,
    pp. 86–87, and 5.2.1, p. 532: if |F(x)| <= L |G(x)| on U(b,r),
    then |F|_{b,r} <= L |G|_{b,r}. *)
Lemma elliptic_ball_l2_dominated (F : X -> V) (G : X -> W) (b : T)
    (r L g : R) :
  0 <= L ->
  is_measure_measurable_function (nu b r) (Ht hP F) ->
  is_measure_measurable_function (nu b r) (Ht hQ G) ->
  elliptic_ball_l2_norm b r (Ht hQ G) = g%:E ->
  (forall x, metric_open_ball b r x -> NP (F x) <= L * NQ (G x)) ->
  (elliptic_ball_l2_norm b r (Ht hP F) <= (L * g)%:E)%E.
Proof.
move=> hL hF hG hg hDom.
pose B := metric_open_ball b r.
have hn := measure_restrict_is_measure hm B.
have hBae : measure_almost_everywhere (nu b r) B :=
  @measure_restrict_outside_null R T mu hm B (~` B) (fun x hx => hx).
have hAE (t : R) : (forall x, B x -> NP (F x) <= t * NQ (G x)) ->
    measure_almost_everywhere (nu b r) [set x | exists v w,
      partial_function_graph (Ht hP F) x v /\
      partial_function_graph (Ht hQ G) x w /\ NP v <= t * NQ w].
  move=> ht.
  apply: (measure_almost_everywhere_mono hn _ hBae)=> x hx.
  by exists (F x), (G x); split; [|split; [|exact: ht]].
have hg0 : 0 <= g.
  have h : (0 <= elliptic_ball_l2_norm b r (Ht hQ G))%E :=
    elliptic_l2_norm_nonnegative hn hG.
  by rewrite hg lee_fin in h.
have [hL0|hLpos] := eqVneq L 0; last first.
  have hLp : 0 < L by rewrite lt_neqAle eq_sym hLpos.
  have [a [ha [_ haL]]] := @elliptic_l2_domination_finite R T V W P Q hP hQ
    (nu b r) hn _ _ L g hLp hF hG hg (hAE L hDom).
  by rewrite /elliptic_ball_l2_norm ha lee_fin.
have hSmall (t : R) : 0 < t -> exists a : R,
    elliptic_ball_l2_norm b r (Ht hP F) = a%:E /\ 0 <= a /\ a <= t * g.
  move=> ht.
  have hDt x : B x -> NP (F x) <= t * NQ (G x).
    move=> hx; apply: le_trans (hDom x hx) _.
    rewrite hL0 mul0r; apply: mulr_ge0; first exact: ltW.
    exact: inner_norm_nonnegative.
  have [a [ha [ha0 hat]]] := @elliptic_l2_domination_finite R T V W P Q hP hQ
    (nu b r) hn _ _ t g ht hF hG hg (hAE t hDt).
  by exists a.
have [a [ha [ha0 ha1]]] := hSmall 1 ltr01.
rewrite ha hL0 mul0r lee_fin.
apply/negPn/negP; rewrite -ltNge=> hapos.
have ht : 0 < a / (g + 1) by rewrite divr_gt0 // ltr_wpDl.
have [a' [ha' [_ ha't]]] := hSmall _ ht.
rewrite ha in ha'; have ea := EFin_inj ha'; rewrite -ea in ha't.
have hlt : a / (g + 1) * g < a.
  rewrite mulrAC ltr_pdivrMr ?ltr_wpDl //.
  by rewrite ltr_pM2l // ltrDl.
lra.
Qed.

(** Source for [elliptic_ball_l2_inclusion]: Federer 2.4.12,
    pp. 86–87, the square norm on a smaller ball is not larger. *)
Lemma elliptic_ball_l2_inclusion (F : X -> V) (b c : T) (r s : R) :
  metric_open_ball b r `<=` metric_open_ball c s ->
  is_measure_measurable_function (nu c s) (Ht hP F) ->
  (elliptic_ball_l2_norm b r (Ht hP F) <=
    elliptic_ball_l2_norm c s (Ht hP F))%E.
Proof.
move=> hBC hF.
have hn := measure_restrict_is_measure hm (metric_open_ball c s).
have h0 := elliptic_l2_norm_nonnegative hn hF.
rewrite /elliptic_ball_l2_norm in h0 *.
case hs : (elliptic_l2_norm (nu c s) (Ht hP F))=> [a| |]; last 2 first.
- exact: leey.
- by rewrite hs in h0.
have hMeas : measure_measurable (nu c s) (metric_open_ball b r).
  exact: measure_restrict_measurable (elliptic_open_ball_measurable b r).
have [a' [ha' [_ ha'a]]] := @elliptic_l2_restriction_finite R T V P hP
  (nu c s) hn (Ht hP F) (metric_open_ball b r) a hMeas hF hs.
rewrite (@elliptic_l2_nested_restriction R T V P hP mu (Ht hP F)
  (metric_open_ball c s) (metric_open_ball b r) hBC) in ha'.
by rewrite ha' lee_fin.
Qed.

End BallL2Comparisons.

Section BallL2Constants.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation nu b r := (measure_restrict mu (metric_open_ball b r)).
Local Notation Ht hB F :=
  (partial_function_total (fun x : T => (F x : inner_metric_space hB))).

Variables (V : lmodType R) (P : V -> V -> R).
Hypothesis hP : is_inner_product P.
Local Notation NP := (inner_norm hP).

(** Source for [elliptic_ball_l2_unit]: Federer 5.2.1, p. 532, and
    2.7.16, p. 135: the constant scalar 1 has square norm
    (alpha(m) r^m)^(1/2) on U(b,r). *)
Lemma elliptic_ball_l2_unit (b : T) (r : R) : 0 < r ->
  elliptic_ball_l2_norm b r (Ht (scalar_inner_productP R)
    (fun _ : X => (1 : R^o))) =
  (Num.sqrt (euclidean_unit_ball_volume R m * r ^+ m))%:E.
Proof.
move=> hr.
pose hS := scalar_inner_productP R.
pose B := metric_open_ball b r.
have hn := measure_restrict_is_measure hm B.
have hBm := elliptic_open_ball_measurable b r.
have hMeas := @elliptic_restricted_continuous_field_measurable R m R^o _ hS
  setT B (fun _ => (1 : R^o)) (fun _ _ => Logic.I)
  (@norm_class_zero_constant R X R^o _ _ (inner_norm_real_norm hS) setT 1
    (fun a _ => norm_full_domain_interior _ a)).
have hI := elliptic_total_l2_squared_integral hn hMeas.
rewrite scalar_inner_normE normr1 expr1n in hI.
have hChi := @CharacteristicFunction.laws R X B.
have hC : is_measure_integral (nu b r)
    (real_total_integrand (fun _ : T => (1 : R)))
    (euclidean_unit_ball_volume R m * r ^+ m)%:E.
  apply: (restricted_integral_zero_extension_iff hm _ _ hBm).2.
  change (is_measure_subset_integral mu B
    (real_total_integrand (fun _ : T => (1 : R)))
    (euclidean_unit_ball_volume R m * r ^+ m)%:E).
  apply: (@real_subset_integral_total R T mu B (fun _ => 1)
    (fun x => 1 * CharacteristicFunction.value R B x) _ _ _).2.
  - by move=> x hx; rewrite (characteristic_on_set hChi hx) mulr1.
  - by move=> x hx; rewrite (characteristic_off_set hChi hx) mulr0.
  have h := @measure_positive_characteristic_integral R X mu hm B
    (CharacteristicFunction.value R B) 1 hChi hBm ltr01.
  by rewrite mul1e elliptic_open_ball_measure in h.
have hEq := measure_integral_unique hI hC.
have h0 := elliptic_l2_norm_nonnegative hn hMeas.
have hTwo : (0 < 2 :> R) by rewrite ltr0n.
have hRoot := congr1 (fun z => extended_positive_power z 2^-1) hEq.
rewrite /= extended_positive_power_root_cancel // in hRoot.
rewrite /elliptic_ball_l2_norm hRoot /=.
have hV : 0 < euclidean_unit_ball_volume R m * r ^+ m.
  exact: mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m hr).
by rewrite -(div1r 2) real_power_positive_square_root.
Qed.

(** Source for [elliptic_ball_l2_constant_bound]: Federer 5.2.14,
    p. 552, |f|_{b,r} <= alpha(m)^(1/2) r^(m/2) c whenever |f| <= c
    on U(b,r). *)
Lemma elliptic_ball_l2_constant_bound (F : X -> V) (b : T) (r c : R) :
  0 < r -> 0 <= c ->
  is_measure_measurable_function (nu b r) (Ht hP F) ->
  (forall x, metric_open_ball b r x -> NP (F x) <= c) ->
  (elliptic_ball_l2_norm b r (Ht hP F) <=
    (c * Num.sqrt (euclidean_unit_ball_volume R m * r ^+ m))%:E)%E.
Proof.
move=> hr hc hF hB.
pose hS := scalar_inner_productP R.
have hMeas := @elliptic_restricted_continuous_field_measurable R m R^o _ hS
  setT (metric_open_ball b r) (fun _ => (1 : R^o)) (fun _ _ => Logic.I)
  (@norm_class_zero_constant R X R^o _ _ (inner_norm_real_norm hS) setT 1
    (fun a _ => norm_full_domain_interior _ a)).
have hD x : metric_open_ball b r x ->
    NP (F x) <= c * inner_norm hS ((fun _ : X => (1 : R^o)) x).
  by move=> hx; rewrite scalar_inner_normE normr1 mulr1; exact: hB.
have h := (@elliptic_ball_l2_dominated R m V R^o P (fun x y : R^o => x * y)
  hP hS F (fun _ => 1) b r c _ hc hF hMeas (elliptic_ball_l2_unit b hr) hD).
exact: h.
Qed.

(** Source for [elliptic_ball_l2_add]: Federer 2.4.12, pp. 86–87,
    and 5.2.1, p. 532, the triangle inequality
    |F + G|_{b,r} <= |F|_{b,r} + |G|_{b,r}, from the Schwarz
    inequality for the pairing (F, G)_{b,r}. *)
Lemma elliptic_ball_l2_add d (e : 'I_d -> V) (he : is_basis e)
    (F G : X -> V) (b : T) (r a c : R) :
  is_measure_measurable_function (nu b r) (Ht hP F) ->
  is_measure_measurable_function (nu b r) (Ht hP G) ->
  is_measure_measurable_function (nu b r) (Ht hP (fun x => F x + G x)) ->
  elliptic_ball_l2_norm b r (Ht hP F) = a%:E ->
  elliptic_ball_l2_norm b r (Ht hP G) = c%:E ->
  (elliptic_ball_l2_norm b r (Ht hP (fun x => (F x + G x)%R)) <=
    (a + c)%:E)%E.
Proof.
move=> hF hG hFG ha hc.
have hn := measure_restrict_is_measure hm (metric_open_ball b r).
have ha0 : 0 <= a.
  have h : (0 <= elliptic_ball_l2_norm b r (Ht hP F))%E :=
    elliptic_l2_norm_nonnegative hn hF.
  by rewrite ha lee_fin in h.
have hc0 : 0 <= c.
  have h : (0 <= elliptic_ball_l2_norm b r (Ht hP G))%E :=
    elliptic_l2_norm_nonnegative hn hG.
  by rewrite hc lee_fin in h.
have hIF := elliptic_total_l2_squared_integral hn hF.
have hIG := elliptic_total_l2_squared_integral hn hG.
have hIFG := elliptic_total_l2_squared_integral hn hFG.
change (is_measure_integral (nu b r)
  (real_total_integrand (fun x => NP (F x) ^+ 2))
  (extended_positive_power (elliptic_ball_l2_norm b r (Ht hP F)) 2)) in hIF.
change (is_measure_integral (nu b r)
  (real_total_integrand (fun x => NP (G x) ^+ 2))
  (extended_positive_power (elliptic_ball_l2_norm b r (Ht hP G)) 2)) in hIG.
rewrite ha /extended_positive_power (real_power_natural_exponent 2%N ha0)
  in hIF.
rewrite hc /extended_positive_power (real_power_natural_exponent 2%N hc0)
  in hIG.
have [p [hp hpb]] := @elliptic_l2_pairing_bound R T V P hP d e he
  (nu b r) hn (Ht hP F) (Ht hP G) a c hF hG ha hc.
have hPI := (@elliptic_total_pairing_integral_iff R T V P (nu b r)
  F G p%:E).1 hp.
have hSum := real_total_integral_add hn
  (real_total_integral_add hn hIF (real_total_integral_scale hn 2 hPI)) hIG.
have hPoint : (fun x => NP (F x + G x) ^+ 2) =
    (fun x => NP (F x) ^+ 2 + 2 * P (F x) (G x) + NP (G x) ^+ 2).
  apply: funext=> x; rewrite !inner_norm_sqr.
  rewrite (bilDl (inner_bilinear hP)) !(bilDr (inner_bilinear hP)).
  rewrite (inner_symmetric hP (G x) (F x)); ring.
rewrite -hPoint in hSum.
have hEq := measure_integral_unique hIFG hSum.
have h0 : (0 <= elliptic_ball_l2_norm b r
    (Ht hP (fun x => (F x + G x)%R)))%E :=
  elliptic_l2_norm_nonnegative hn hFG.
have hTwo : (0 < 2 :> R) by rewrite ltr0n.
rewrite -(extended_positive_power_order_embedding h0 _ hTwo); last first.
  by rewrite lee_fin addr_ge0.
change (extended_positive_power
  (elliptic_ball_l2_norm b r (Ht hP (fun x => (F x + G x)%R))) 2 <=
  extended_positive_power (a + c)%:E 2)%E.
rewrite hEq /extended_positive_power
  (real_power_natural_exponent 2%N (addr_ge0 ha0 hc0)) lee_fin.
have hp' : p <= a * c := le_trans (ler_norm p) hpb.
rewrite sqrrD; lra.
Qed.
End BallL2Constants.
