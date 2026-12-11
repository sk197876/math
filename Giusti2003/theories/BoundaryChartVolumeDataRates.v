(** Giusti (2003), section 10.3, the regular-boundary argument.
    Feed the gradient Morrey and Campanato bounds into the
    lower-order term of the Hessian equation. Keep the two
    volume budgets used in (10.45) explicit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerProductUP InnerMetric InnerNorm InnerNormInequalities
  Hom HilbertFormCompactness RealNormUP FiniteNormMetricPolish
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction FiniteBorelProductRestriction
  PartialFunctionBasic MeasurableFunctionUP RestrictedFunctionMeasurability MeasurableTotalBasic
  SummableRealFunctionUP RealPower RealPowerExponentOrder.
From Giusti2003 Require Import BoundaryHalfCube BoundaryActualTraceErrors.
From Giusti2003 Require Import BoundaryLowerOrderRadiusBudget.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartVolumeDataRates.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Variable outer beta : R.
Hypotheses (hOuter1 : outer <= 1) (hBeta : 0 < beta) (hBetaM : beta < m%:R)
  (hM2 : m%:R <= beta+2).
Variables (g : X -> Y) (F : X -> H) (P : X -> Hom H Y).
Variables (C L A B S : R).
Hypotheses (hC : 0 <= C) (hL : 0 <= L) (hA : 0 <= A) (hB : 0 <= B) (hS : 0 <= S)
  (hP0 : forall w, NY (P 0 w) <= C*NH w)
  (hP : forall s, 0 < s -> s < outer -> forall x, Q s x ->
    NY (P x (F x)-P 0 (F x)) <= (L*s)*NH (F x)).
Local Notation V x := (g x+P x (F x)).
Local Notation pow s := (real_power s m%:R).
Hypotheses (hV : M (Q outer) YT (fun x => V x))
  (hg : forall s, 0 < s -> s < outer -> exists q, MY (Q s) g q /\ q <= A*pow s)
  (hf : forall s, 0 < s -> s < outer -> exists q, MH (Q s) F q /\ q <= B*real_power s beta)
  (hsF : forall s, 0 < s -> s < outer -> exists f0 q, MH (Q s) (fun x => F x-f0) q /\ q <= S*pow s).

Theorem giusti_10_13_chart_volume_rates :
  let B0 := 3*(A+C^+2*B+L^+2*B) in
  let S0 := 3*(A+C^+2*S+L^+2*B) in
  0 <= B0 /\ 0 <= S0 /\
    (forall s, 0 < s -> s < outer -> exists q, MY (Q s) (fun x => V x) q /\ q <= B0*real_power s beta) /\
    forall s, 0 < s -> s < outer -> exists c q, MY (Q s) (fun x => V x-c) q /\ q <= S0*pow s.
Proof.
move=> B0 S0.
pose P0 x := (-1:R)*:P x.
have hPneg w : NY (P0 0 w) <= C*NH w by rewrite /P0 hom_scaleE scaleN1r inner_normN; exact: hP0 w.
have hVar s (hs : 0 < s) (hS0 : s < outer) : measure_almost_everywhere (mu (Q s))
    [set x : E | NY (P0 x (F x)-P0 0 (F x)) <= (L*s)*NH (F x)].
  apply: (@measure_almost_everywhere_mono R E (mu (Q s)) (hm (Q s)) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb (Q s)))=> x hx.
  have e0 : P0 x (F x)-P0 0 (F x) = -(P x (F x)-P 0 (F x)).
    by rewrite /P0 !hom_scaleE !scaleN1r opprB opprK addrC.
  by rewrite /= e0 inner_normN; exact: @hP s hs hS0 x hx.
have hVS s (hS0 : s < outer) : M (Q s) YT (fun x => V x).
  have hSub := @giusti_10_7_half_cube_nested R n s outer (ltW hS0).
  have h := @measurable_function_for_restricted_measure R E YT (mu (Q outer)) (hm (Q outer)) (Q s) _ hV.
  by rewrite (@measure_restrict_nested_subset R E Leb (Q outer) (Q s) hSub) in h.
have hSep := @finite_norm_metric_separable R Y NY (inner_norm_real_norm hY) k
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hMeas s (hS0 : s < outer) w : M (Q s) YT (fun x => V x-w).
  exact: (@giusti_10_5_actual_field_difference_measurable R E Y _ hY (mu (Q s)) (hm (Q s)) hSep
    (fun x => V x) (fun x => w) (@hVS s hS0) (@measurable_total_constant R E YT (mu (Q s)) (hm (Q s)) w)).
have hPos w (hw : 0 <= w) : 0 <= 3*(A+C^+2*w+L^+2*B).
  exact: mulr_ge0 (ler0n R 3) (addr_ge0 (addr_ge0 hA (mulr_ge0 (sqr_ge0 _) hw)) (mulr_ge0 (sqr_ge0 _) hB)).
split; first exact (hPos B hB).
split; first exact (hPos S hS).
have eV : (fun x => g x-P0 x (F x)) = fun x => V x.
  by apply: funext=> x; rewrite /P0 hom_scaleE scaleN1r opprK.
split.
- move=> s hs hS0.
  have [q [hq hQ]] := @hg s hs hS0.
  have [d [hd hD]] := @hf s hs hS0.
  have eG : (fun x => (NY (g x-(0:Y)))^+2) = fun x => (NY (g x))^+2.
    by apply: funext=> x; rewrite subr0.
  have eF : (fun x => (NH (F x-(0:H)))^+2) = fun x => (NH (F x))^+2.
    by apply: funext=> x; rewrite subr0.
  have e0 : ((0:Y)-P0 0 (0:H)) = 0 by rewrite linear0 subr0.
  have hV0 : M (Q s) YT (fun x => g x-P0 x (F x)-((0:Y)-P0 0 (0:H))).
    have e : (fun x => g x-P0 x (F x)-((0:Y)-P0 0 (0:H))) = fun x => V x.
      by apply: funext=> x; rewrite e0 subr0 /P0 hom_scaleE scaleN1r opprK.
    by rewrite e; exact: @hVS s hS0.
  have hQ0 := le_trans hQ (@ler_wpM2l R _ hA _ _
    (@real_power_exponent_order_below_one R s beta m%:R (ltW hs) (le_trans (ltW hS0) hOuter1) hBeta (ltW hBetaM))).
  have [w [hw /andP[_ hW]]] := @giusti_10_13_lower_order_radius_budget R E H Y _ _ hH hY
    (mu (Q s)) (hm (Q s)) P0 (P0 0) F g 0 0 s beta beta q d d A B B C L hs
    (le_trans (ltW hS0) hOuter1) hBeta ltac:(lra) hB hC hL hPneg (@hVar s hs hS0) hV0
    (eq_ind_r (fun f => I (Q s) f q) hq.2 eG) hQ0 (eq_ind_r (fun f => I (Q s) f d) hd.2 eF) hD hd.2 hD.
  exists w; split; last exact hW.
  split; first exact: @hVS s hS0.
  apply: (measure_integral_graph_equivalent _ hw)=> x y.
  by rewrite !real_total_integrand_graph e0 subr0 /P0 hom_scaleE scaleN1r opprK.
move=> s hs hS0.
have [q [hq hQ]] := @hg s hs hS0.
have [d [hd hD]] := @hf s hs hS0.
have [f0 [b [hb hBf]]] := @hsF s hs hS0.
pose c := (0:Y)-P0 0 f0.
have eG : (fun x => (NY (g x-(0:Y)))^+2) = fun x => (NY (g x))^+2.
  by apply: funext=> x; rewrite subr0.
have e0 : (fun x => g x-P0 x (F x)-c) = fun x => V x-c.
  by apply: funext=> x; rewrite /P0 hom_scaleE scaleN1r opprK.
have hV0 : M (Q s) YT (fun x => g x-P0 x (F x)-c) by rewrite e0; exact: @hMeas s hS0 c.
have [w [hw /andP[_ hW]]] := @giusti_10_13_lower_order_radius_budget R E H Y _ _ hH hY
  (mu (Q s)) (hm (Q s)) P0 (P0 0) F g f0 0 s beta m%:R q b d A S B C L hs
  (le_trans (ltW hS0) hOuter1) ltac:(by rewrite ltr0n) hM2 hB hC hL hPneg (@hVar s hs hS0)
  hV0 (eq_ind_r (fun f => I (Q s) f q) hq.2 eG) hQ hb.2 hBf hd.2 hD.
exists c,w; split; last exact hW.
split; first exact: @hMeas s hS0 c.
apply: (measure_integral_graph_equivalent _ hw)=> x y.
by rewrite !real_total_integrand_graph -[V x-c](congr1 (fun f => f x) e0).
Qed.
End BoundaryChartVolumeDataRates.
