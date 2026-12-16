(** Calderón–Zygmund (1952), Chapter I. The weak estimate
    from an integrable majorant off an exceptional set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import MeasureAlmostUP MeasureAlmostBasic MeasureSplit
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP ExtendedRealOrderTopology
  MeasureNonnegativeThresholdBound MeasureIntegralBounds MeasureIntegralUniqueness.

From Federer Require Import CountableOrderIntervals PartialExtendedOrderLoci.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakMajorant.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [cz_superlevel]: blueprint eq:notation:chebyshev
    at exponent one. Only the majorant needs to be measurable. *)
Lemma cz_superlevel (F : X -> R) (b t : R) (E : set X) :
  int F b -> (forall x, 0 <= F x) -> 0 < t ->
  (forall x, E x -> t < F x) -> (mu E <= (b/t)%:E)%E.
Proof.
move=> fi nn tp bound.
pose A := [set x | t < F x].
have ma : measure_measurable mu A.
  have q := @measurable_function_open_preimage R X (extended_real_line R) mu
    _ fi.1 [set y | (t%:E < y)%E] (@order_strict_upper_ray_open _
      [the orderTopologicalType _ of order_topology (\bar R)] t%:E).
  have e : A = partial_function_preimage (real_total_integrand F) [set y | (t%:E < y)%E].
    apply/seteqP; split=> x.
    + move=> hx; exists (F x)%:E; by rewrite real_total_integrand_graph /= lte_fin.
    by move=> [y [hy gt]]; move: hy gt; rewrite real_total_integrand_graph=> <-; rewrite /= lte_fin.
  by rewrite e.
have sf := @real_total_integral_scale R X mu mm F b t^-1 fi.
have sup x : A x -> exists y, partial_function_graph
    (real_total_integrand (fun z => t^-1*F z)) x y /\ (1%:E <= y)%E.
  move=> hx; exists (t^-1*F x)%:E; split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin mulrC ler_pdivlMr // mul1r; exact: ltW hx.
have ae : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand (fun z => t^-1*F z))).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
  exists (t^-1*F x)%:E; split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin mulr_ge0 ?invr_ge0 ?nn ?ltW.
have cmp := nonnegative_threshold_lower_integral_bound mm ma ler01 sup ae.
rewrite mul1e (measure_lower_integral_unique (measure_lower_integral_specification _ _)
  sf.2.2) mulrC in cmp.
exact (le_trans (measure_mono mm bound) cmp).
Qed.

(** Source for [cz_weak_majorant]: blueprint eq:weak:inclusion,
    eq:weak:A2 and eq:weak:A3. Apply Chebyshev once to the
    sum of the square of the good part and the majorant for
    the bad part. *)
Theorem cz_weak_majorant (E J : set X) (F G H : X -> R) (u b t M C L D : R) :
  0 < t -> int (fun x => (G x)^+2) u -> int H b ->
  (forall x, 0 <= H x) ->
  (forall x, E x -> ~ J x -> `|F x| <= `|G x| + H x) ->
  (mu J <= (D*M/t)%:E)%E -> u <= C*t*M -> b <= L*M ->
  (mu [set x | E x /\ (t < `|F x|)%R] <= ((D+2*(C+L))*M/t)%:E)%E.
Proof.
move=> tp gi hi hn bound small ug bh.
pose S := [set x | E x /\ t < `|F x|].
pose W x := 2*(t^-1*(G x)^+2 + H x).
have wi : int W (2*(t^-1*u+b)).
  apply: (@real_total_integral_scale R X mu mm _ _ 2).
  exact (real_total_integral_add mm (@real_total_integral_scale R X mu mm _ _ t^-1 gi) hi).
have nn x : 0 <= W x.
  rewrite /W; apply: mulr_ge0 (ler0n R 2) _; apply: addr_ge0 (hn x).
  by rewrite mulr_ge0 ?sqr_ge0 ?invr_ge0 ?ltW.
have major x : (S `\` J) x -> t < W x.
  move=> [[ex gt] off]; have more := lt_le_trans gt (bound x ex off).
  rewrite /W -(ltr_pM2l tp).
  have eq : t * (2*(t^-1*(G x)^+2 + H x)) = 2*((G x)^+2+t*H x).
    by rewrite mulrCA mulrDr mulrA mulfV ?(gt_eqF tp) // mul1r.
  rewrite eq -[G x ^+ 2]ger0_norm ?sqr_ge0 // normrX.
  have q := sqr_ge0 (t-`|G x|).
  have pos := (ltr_pM2l tp t (`|G x| + H x)).
  have prod : t*t < t*(`|G x|+H x) by rewrite pos.
  nra.
have wc := cz_superlevel wi nn tp major.
have sub : S `<=` J `|` (S `\` J).
  by move=> x sx; case: (pselect (J x))=> jx; [left|right; split].
apply: (le_trans (@measure_binary_cover R X mu mm S J _ sub)).
apply: (le_trans (leeD small wc)); rewrite -EFinD lee_fin.
have up : t^-1*u <= C*M.
  by rewrite mulrC ler_pdivrMr // [C*M*t]mulrAC.
have eq : (D+2*(C+L))*M/t = D*M/t + 2*(C*M+L*M)/t by ring.
rewrite eq lerD2l ler_pM2r ?invr_gt0 // ler_pM2l ?ltr0n //.
exact: lerD up bh.
Qed.
End WeakMajorant.
