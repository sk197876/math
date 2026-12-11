(** Federer (1969), 5.2.4, p. 538, measurability and the segment
    integrals of the actual scalar remainder majorant. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanLebesgueHaar RealMetricBackground InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP ContinuousBorelPreimages NormedStieltjesLocal
  EuclideanBallVolume AffineDilation CoveringFamilyUP MetricClosedBalls
  StieltjesSubstitution SegmentRetractionTopology StieltjesBorelRegularity
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct CharacteristicBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed TopologicalProductMaps
  TopologicalBorel BorelFamilyBasic BorelRegularMeasureUP BorelRegularRestriction
  ProductMeasure ProductRectangleValue ProductBorelRegularity
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere MeasureIntegralUP MeasureIntegralAlmostEquality
  PartialFunctionUP SummableRealFunctionUP LebesgueScalarMeasure
  ExtendedRealOrderTopology CountablyMeasurableUP NormedStieltjesUP
  ContinuousCommonPair SobolevTaylorMeasurability SobolevTaylorSegment SobolevTaylorTimeIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TaylorJoint.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation T := (real_line_metric R).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation B := (@sobolev_taylor_time_domain R).
Variable (b : X) (r : R).
Local Notation A := (metric_open_ball b r).
Local Notation mu := (measure_restrict L A).
Local Notation nu := (measure_restrict L1 B).
Local Notation hm := (@measure_restrict_is_measure R X L (euclidean_lebesgue_is_measure R m) A).
Local Notation hn := (@measure_restrict_is_measure R T L1 (lebesgue_scalar_is_measure R) B).
Local Notation joint := (@product_measure R X T mu nu hm hn).
Local Notation K := (r^+k.+1 / Num.sqrt ((k.+1`!)%:R : R)).
Variable g : X -> T.
Local Notation P := (fun p : X*T => (@affine_dilation R (R_n R m) b (1-p.2) p.1 : X)).
Local Notation W := (fun t : T => (k.+1%:R * K * (1-t)^+k : T)).
Local Notation F := (fun p : X*T => (k.+1%:R * K * ((1-p.2)^+k * g (P p)) : T)).
Local Notation G := (fun p : X*T => if pselect (B p.2) then F p else 0).

(** Source for [sobolev_taylor_parameter_weight_continuous]: the
    polynomial weight in the parameter integral of Federer 5.2.4,
    p. 538, is continuous on the scalar line. *)
Lemma sobolev_taylor_parameter_weight_continuous : continuous W.
Proof.
have hC : continuous (fun t : T => (1-t : T)).
  move=>t; apply: (@continuousB R R^o [the topologicalType of T]
    (fun _ => 1) (fun u => u) t); first exact: cst_continuous.
  exact: cvg_id.
have hPower j : continuous (fun t : T => ((1-t)^+j : T)).
  elim: j=> [|j ih].
  - have h0 : (fun t : T => ((1-t)^+0 : T)) = (fun _ : T => (1 : T)).
      by apply: funext=>t; rewrite expr0.
    rewrite h0; exact: cst_continuous.
  - have hS : (fun t : T => ((1-t)^+j.+1 : T)) =
        (fun t : T => ((1-t)*(1-t)^+j : T)).
      by apply: funext=> t; rewrite exprS.
    rewrite hS=> t.
    exact: (@continuousM R [the topologicalType of T] _ _ t (hC t) (ih t)).
move=> t; apply: (@continuousM R [the topologicalType of T]
  (fun _ => k.+1%:R * K) (fun s => (1-s)^+k) t).
- exact: cst_continuous.
- exact: hPower k t.
Qed.

(** Source for [sobolev_taylor_joint_majorant_measurable]: the
    actual joint scalar integrand in Federer 5.2.4, p. 538, for the
    Fubini step. Its nonzero locus belongs to a finite product
    of restricted Lebesgue measures. *)
Lemma sobolev_taylor_joint_majorant_measurable :
  0 < r -> is_borel_function g ->
  is_countably_measure_measurable_function joint
    (0 : extended_real_line R) (real_total_integrand G).
Proof.
move=> hr hg.
have hAB : borel_set A := open_borel_set (metric_open_ball_open b r).
have hBB : borel_set B.
  have he : B = [set t:T | 0 <= t] `&` [set t:T | t < 1].
    apply/seteqP; split=>t /=; first by move/andP.
    move=> [h0 h1].
    change (is_true (0 <= t < 1)).
    by rewrite h0 h1.
  rewrite he.
  apply: (borel_family_binary_intersection (borel_sets_family T)).
  - apply: closed_borel_set; exact: closed_ge.
  - apply: open_borel_set; exact: open_lt.
have hBall : mu setT = (euclidean_unit_ball_volume R m * r^+m)%:E.
  rewrite /measure_restrict setIT /metric_open_ball.
  have hNorm : [set x : X | mdist b x < r] = [set x : X | `|x-b| < r].
    apply/seteqP; split=>x; by rewrite /= inner_metric_distanceE
      (real_seminorm_subtract (inner_norm_real_norm (@euclidean_inner_productP R m)).1 b x)
      inner_norm_topologyE.
  rewrite hNorm.
  exact: euclidean_ball_measure hr.
have [U hU] := @euclidean_countable_open_base R m.
have [V hV] := @real_line_countable_open_base_exists R.
have hRegSpace := borel_regular_restrict_borel (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_borel_regular R m) hAB.
have hRegTime := borel_regular_restrict_borel (lebesgue_scalar_is_measure R)
  (lebesgue_scalar_borel_regular R) hBB.
have hReg := @product_measure_borel_regular R X T mu nu hm hn U V hU hV hRegSpace hRegTime.
have hProd := @product_measure_is_measure R X T mu nu hm hn.
have hTotalFinite : (joint (setT : set (X*T)) < +oo)%E.
  have hNonnegative := measure_nonnegative hn (setT : set T).
  have hFinite : nu setT \is a fin_num.
    rewrite (ge0_fin_numE hNonnegative) /measure_restrict setIT.
    have hSub : B `<=` (`[0,1] : set T).
      move=>t /andP[ht0 ht1]; by rewrite /= in_itv /= ht0 (ltW ht1).
    have hLe := @measure_mono R T L1 (lebesgue_scalar_is_measure R) _ _ hSub.
    rewrite (@lebesgue_scalar_segment R 0 1 ler01) in hLe.
    exact: le_lt_trans hLe (ltry _).
  have hWhole := @product_measure_rectangle_value R X T mu nu hm hn setT setT
    (measure_measurable_whole hm) (measure_measurable_whole hn).
  rewrite (@setXTT X T) in hWhole.
  have hValue : (mu setT * nu setT < +oo)%E.
    by rewrite hBall -(fineK hFinite) -EFinM ltry.
  exact (eq_ind_r (fun v : \bar R => is_true ((v < +oo)%E)) hValue hWhole).
have hG : is_borel_function G.
  have hBorelWeight := borel_function_composition
    (continuous_borel_function (@second_projection_continuous X T))
    (continuous_borel_function sobolev_taylor_parameter_weight_continuous).
  have hBorelComp := borel_function_composition
    (continuous_borel_function (@sobolev_affine_segment_continuous R (R_n R m) _ _ b)) hg.
  have hBorelF := borel_finite_real_product hBorelWeight hBorelComp.
  have hFEq : (fun p:X*T => (W p.2 * g (P p) : T)) = F.
    apply: funext=>p; ring.
  rewrite hFEq in hBorelF.
  have hCut : borel_set [set p:X*T | B p.2].
    exact: (@continuous_borel_preimage (X*T)%type T snd
      (@second_projection_continuous X T) B hBB).
  have hInd := (@borel_iff_characteristic_borel R (X*T)%type [set p:X*T | B p.2]).1 hCut.
  have hMul := borel_finite_real_product hInd hBorelF.
  have hEqG : (fun p:X*T => (@CharacteristicFunction.value R (X*T)%type
      [set p:X*T | B p.2] p * F p : T)) = G.
    apply: funext=>p.
    pose hLaw := @CharacteristicFunction.laws R (X*T)%type [set p:X*T | B p.2].
    case: pselect=>hp.
    - by rewrite (characteristic_on_set hLaw hp) mul1r.
    - by rewrite (characteristic_off_set hLaw hp) mul0r.
  by rewrite -hEqG.
exact (@sobolev_borel_scalar_countably_measurable R (X*T)%type
  joint hProd (borel_regular_borel_measurable hProd hReg) G hTotalFinite hG).
Qed.

(** Source for [sobolev_taylor_joint_majorant_segment]: the scalar
    remainder majorant in Federer 5.2.4, p. 538, has equal scalar
    Stieltjes and Lebesgue integrals in the segment parameter. *)
Lemma sobolev_taylor_joint_majorant_segment (x : X) :
  A x -> (forall y, A y -> {for y, continuous g}) ->
  exists c, has_normed_stieltjes_integral (fun t : R^o => `|t|) (fun t => F (x,t)) id 0 1 c /\
    is_measure_integral nu (real_total_integrand (fun t => G (x,t))) c%:E.
Proof.
move=> hx hg.
pose clamp := (@segment_retraction R 0 1 : T -> T).
pose segment (t : T) := P (x,clamp t).
have hSeg : continuous segment.
  have hPair : continuous (fun t : T => (x,clamp t)).
    apply: continuous_common_domain_pair; first exact: cst_continuous.
    exact: segment_retraction_continuous.
  move=> t; exact: continuous_comp (hPair t)
    (@sobolev_affine_segment_continuous R (R_n R m) _ _ b (x,clamp t)).
have hIn t : A (segment t).
  have ht := @segment_retraction_bounds R 0 1 t ler01.
  change (is_true (mdist b (segment t) < r)).
  rewrite inner_metric_distanceE (real_seminorm_subtract
    (inner_norm_real_norm (@euclidean_inner_productP R m)).1 b (segment t)).
  have hx' : inner_norm (@euclidean_inner_productP R m) (x-b) < r.
    change (is_true (mdist b x < r)) in hx.
    rewrite inner_metric_distanceE
      (real_seminorm_subtract (inner_norm_real_norm (@euclidean_inner_productP R m)).1 b x) in hx.
    exact hx.
  exact: sobolev_affine_segment_in_ball ht hx'.
pose H (t:T) : T := W t * g (segment t).
have hH : continuous H.
  move=> t; apply: (@continuousM R [the topologicalType of T] W
    (fun s => g (segment s)) t).
  - exact: (@sobolev_taylor_parameter_weight_continuous t).
  - exact: continuous_comp (hSeg t) (hg (segment t) (hIn t)).
have hE t : 0 <= t <= 1 -> H t = F (x,t).
  move=>ht; rewrite /H /segment /clamp segment_retraction_id //=.
  ring.
have [c [hc hi]] := @sobolev_taylor_continuous_time_integral R H hH.
exists c; split.
- exact: (normed_stieltjes_integral_segment_agreement hE hc).
- apply: (@measure_integral_almost_equal R T nu hn _ _ _ hi).
  apply/restricted_almost_everywhere_iff.
  apply: (@measure_almost_everywhere_mono R T L1 (lebesgue_scalar_is_measure R) setT _ _
    (measure_almost_everywhere_true (lebesgue_scalar_is_measure R)))=> t _ ht.
  have /andP [ht0 ht1] := ht.
  have ht' : 0 <= t <= 1 by rewrite ht0 ltW.
  exists (H t)%:E; rewrite !real_total_integrand_graph (hE t ht') /=.
  by case: pselect=>[hB|hN]; [split|exfalso; exact: hN ht].
Qed.
End TaylorJoint.
