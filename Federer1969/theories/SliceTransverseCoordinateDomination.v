(** Federer (1969), 4.3.11, p. 449: a bounded chart coefficient,
    locally constant away from the boundary, can be integrated
    against a compactly supported continuous coefficient on every
    coordinate fibre. Bounded convergence at the prescribed level
    uses 2.4.9, p. 85. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanBlockCoordinates EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  RealMetricBackground TopologicalProductMaps TopologicalBorel BorelRegularMeasureUP
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureCharacteristicIntegral MeasurableFunctionUP
  SummableRealFunctionUP PartialFunctionBasic CharacteristicFunctionUP CharacteristicFunctionSealed MetricClosedBalls
  BoundedSubsetSummability SummableRealArithmetic MapSliceMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateDomination.
Variable R : realType.
Variables n k : nat.
Local Notation I d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation X := (I (n+k)).
Local Notation Y := (I n).
Local Notation Z := (I k).
Local Notation Leb d := (@euclidean_lebesgue_measure R d).
Local Notation hLeb d := (euclidean_lebesgue_is_measure R d).
Local Notation join := (@euclidean_block_join R n k).
Local Notation split := (@euclidean_block_split R n k).

(** Source for [slice_transverse_compact_borel_summable]: the
    finite-support domination used in the coordinate case of
    Federer 4.3.11, p. 449, by 2.4.4 and 2.4.9, pp. 82–85. *)
Local Lemma slice_transverse_compact_borel_summable d (v : I d -> R) (K : set (I d)) b :
  compact K -> is_borel_function (fun x=>(v x:real_line_metric R)) -> 0<=b ->
  (forall x, `|v x| <= b) -> (forall x, ~K x -> v x=0) ->
  is_measure_summable (Leb d) (real_total_integrand v).
Proof.
move=> hK hV hb hBound hOut.
have hKB := closed_borel_set (compact_closed (@metric_hausdorff R (I d)) hK).
pose hReg := euclidean_lebesgue_borel_regular R d.
have hKM := borel_regular_borel_measurable (hLeb d) hReg hKB.
have hVF := @map_slice_borel_real_measurable R (I d) (Leb d) (hLeb d)
  (borel_regular_borel_measurable (hLeb d) hReg) v hV.
pose chi := @CharacteristicFunction.value R (I d) K.
pose hChi := @CharacteristicFunction.laws R (I d) K.
apply: (@bounded_supported_partial_summable R (I d) (Leb d) (real_total_integrand v) K chi b
  (hLeb d) hKM (@euclidean_compact_finite R d K hK) hChi hb hVF).
apply: (measure_almost_everywhere_mono (hLeb d) _ (measure_almost_everywhere_true (hLeb d)))=> x _.
exists (v x); split; first exact/real_total_integrand_graph.
change (is_true (`|v x| <= b*chi x)).
case: (pselect (K x))=> hx.
- by rewrite /chi (characteristic_on_set hChi hx) mulr1.
- by rewrite /chi (characteristic_off_set hChi hx) (hOut x hx) mulr0 normr0.
Qed.

Variables (theta phi : X -> R) (K B : set X) (b c : R) (z : Y).
Hypotheses (hK : compact K) (hb : 0<=b) (hc : 0<=c)
  (hTheta : is_borel_function (fun x => (theta x : real_line_metric R)))
  (hPhi : continuous (fun x => (phi x : real_line_metric R)))
  (hThetaBound : forall x, `|theta x| <= b)
  (hPhiBound : forall x, `|phi x| <= c)
  (hPhiOff : forall x, ~K x -> phi x = 0).
Hypothesis hLocal : forall x, ~B x -> phi x!=0 -> exists O : set X,
  open O /\ O x /\ forall y, O y -> theta y = theta x.
Hypothesis hNull : Leb k [set w | B (join (z,w))] = 0%E.
Local Notation u := (fun x : X=>theta x*phi x).

(** Source for [slice_transverse_coordinate_domination]: the
    locally constant top coefficient and continuous test in
    Federer 4.3.11, p. 449, with a single summable vertical majorant. *)
Theorem slice_transverse_coordinate_domination :
  exists H : Z -> R, is_measure_summable (Leb (n+k)) (real_total_integrand u) /\
    (forall y : Y, is_measure_summable (Leb k) (real_total_integrand (fun w=>u (join (y,w))))) /\
    is_measure_summable (Leb k) (real_total_integrand H) /\
    (forall y : Y, measure_almost_everywhere (Leb k) [set w | `|u (join (y,w))|<=H w]) /\
    measure_almost_everywhere (Leb k) [set w | forall e : R, 0<e -> exists r : R,
      0<r /\ forall y : Y, mdist y z<r -> `|u (join (y,w))-u (join (z,w))|<e].
Proof.
pose W := (fun x : X => (split x).2) @` K.
have hSecond : continuous (fun x : X => (split x).2 : Z).
  move=> x; exact: (continuous_comp (@euclidean_block_split_continuous R n k x)
    (@second_projection_continuous Y Z (split x))).
have hW : compact W := continuous_compact (continuous_subspaceT hSecond) hK.
have hWB := closed_borel_set (compact_closed (@metric_hausdorff R Z) hW).
have hWM := borel_regular_borel_measurable (hLeb k) (euclidean_lebesgue_borel_regular R k) hWB.
pose chi := @CharacteristicFunction.value R Z W.
pose hChi := @CharacteristicFunction.laws R Z W.
pose H w := b*c*chi w.
have hHb : 0 <= b*c := mulr_ge0 hb hc.
have hU : is_borel_function (fun x => (u x:real_line_metric R)) :=
  borel_finite_real_product hTheta (continuous_borel_function hPhi).
have hBound x : `|u x| <= b*c.
  rewrite normrM; exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hThetaBound x) (hPhiBound x).
have hOff x : ~K x -> u x=0 by move=> hx; rewrite hPhiOff // mulr0.
have hAll := @slice_transverse_compact_borel_summable (n+k)%N u K (b*c) hK hU hHb hBound hOff.
have hOne y : continuous (fun w : Z => (join (y,w) : X)).
  have hp := @topological_pair_continuous Z Y Z (fun _=>y) id
    (@cst_continuous Z Y y) (fun _ A hA=>hA).
  move=> w; exact: (continuous_comp (@hp w) (@euclidean_block_join_continuous R n k (y,w))).
have hWOff (y : Y) w : ~W w -> u (join (y,w))=0.
  move=> hw; apply: hOff=> hIn; apply: hw.
  exists (join (y,w)); first exact: hIn.
  by rewrite euclidean_block_joinK.
have hSection y : is_measure_summable (Leb k) (real_total_integrand (fun w=>u (join (y,w)))).
  apply: (@slice_transverse_compact_borel_summable k _ W (b*c) hW _ hHb
    (fun w=>hBound (join (y,w))) (hWOff y)).
  exact: (borel_function_composition (continuous_borel_function (hOne y)) hU).
have hWfin : Leb k W \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative (hLeb k) W)); exact: euclidean_compact_finite hW.
have hChar : is_measure_integral (Leb k) (real_total_integrand chi) (fine (Leb k W))%:E.
  rewrite fineK //.
  exact: (@measure_characteristic_integral R Z (Leb k) (hLeb k) W chi hChi hWM).
have hH : is_measure_summable (Leb k) (real_total_integrand H).
  exists (b*c*fine (Leb k W)); exact: (@real_total_integral_scale R Z (Leb k)
    (hLeb k) chi (fine (Leb k W)) (b*c) hChar).
exists H; split=> //; split=> //; split=> //; split.
- move=> y; apply: (measure_almost_everywhere_mono (hLeb k) _ (measure_almost_everywhere_true (hLeb k)))=> w _.
  change (is_true (`|u (join (y,w))| <= H w)).
  case: (pselect (W w))=> hw.
  + by rewrite /H /chi (characteristic_on_set hChi hw) mulr1.
  + by rewrite /H /chi (characteristic_off_set hChi hw) mulr0 hWOff // normr0.
have hAE : measure_almost_everywhere (Leb k) [set w | ~B (join (z,w))].
  by rewrite /measure_almost_everywhere setCK.
apply: (measure_almost_everywhere_mono (hLeb k) _ hAE)=> w hw e he.
have hJoin : continuous (fun y : Y => (join (y,w) : X)).
  have hp := @topological_pair_continuous Y Y Z id (fun _=>w)
    (fun _ U hU=>hU) (@cst_continuous Y Z w).
  move=> y; exact: (continuous_comp (@hp y) (@euclidean_block_join_continuous R n k (y,w))).
have hPhiW := continuous_comp (@hJoin z) (@hPhi (join (z,w))).
have hbp : 0 < b+1 := ltr_wpDl hb ltr01.
pose t := e/(b+1).
have ht : 0<t := divr_gt0 he hbp.
have hGoal : nbhs (phi (join (z,w)) : real_line_metric R)
    [set a | mdist (phi (join (z,w)) : real_line_metric R) a < t].
  apply: open_nbhs_nbhs; split.
  - exact: (@metric_open_ball_open R (real_line_metric R) (phi (join (z,w))) t).
  by change (is_true (mdist (phi (join (z,w)) : real_line_metric R) (phi (join (z,w)))<t)); rewrite mdistxx.
have [s hs hS] := (metricType_numDomainType.nbhs_mdistP z _).1 (hPhiW _ hGoal).
have hSize y : mdist y z<s -> `|phi (join (y,w))-phi (join (z,w))|<t.
  move=> hy; have hy' : mdist z y<s by rewrite metric_sym.
  have hsmall := hS y hy'.
  change (is_true (mdist (phi (join (z,w)) : real_line_metric R)
    (phi (join (y,w)) : real_line_metric R) < t)) in hsmall.
  by rewrite real_line_metric_distanceE distrC in hsmall.
have hTimes y : mdist y z<s ->
    `|theta (join (y,w))| * `|phi (join (y,w))-phi (join (z,w))| < e.
  move=> hy.
  have hNorm : `|theta (join (y,w))|<=b+1 by have := hThetaBound (join (y,w)); lra.
  have hv := normr_ge0 (phi (join (y,w))-phi (join (z,w))).
  apply: le_lt_trans (@ler_wpM2r R _ hv _ _ hNorm) _.
  have hh := @hSize y hy.
  by move: hh; rewrite /t (ltr_pdivlMr _ _ hbp) [(_ * (b+1))]mulrC.
case: (boolP (phi (join (z,w)) == 0))=> [/eqP e0|h0].
  exists s; split=> // y hy; rewrite e0 mulr0 subr0 normrM.
  by have h := @hTimes y hy; rewrite e0 subr0 in h.
have [O [hO [hzO hQ]]] := @hLocal (join (z,w)) hw h0.
have hG : nbhs z ((fun y : Y=>join (y,w)) @^-1` O) :=
  @hJoin z O (open_nbhs_nbhs (conj hO hzO)).
have [r hr hR] := (metricType_numDomainType.nbhs_mdistP z _).1 hG.
exists (Num.min r s); split; first by rewrite lt_min hr hs.
move=> y; rewrite lt_min=> /andP [hyR hyS].
have hq : theta (join (y,w)) = theta (join (z,w)).
  apply: (@hQ (join (y,w))); apply: (@hR y).
  by change (is_true (mdist z y<r)); rewrite metric_sym.
by rewrite -hq -mulrBr normrM; exact: (@hTimes y hyS).
Qed.
End CoordinateDomination.
