(** Giusti (2003), section 10.3, the regular-boundary argument.
    Apply the spherical and interior gluing to the single
    gradient field in the proof of Theorem 10.15. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom
  MeasureUP MeasureFiniteClosure MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionBasic CoveringFamilyUP MetricClosedBalls ClassOneWeakHarmonic
  MeasurableTotalBasic RestrictedFunctionMeasurability FiniteBorelProductRestriction RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryBallCampanatoGluing InteriorHessianMomentRestriction
  BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallGradientGluing.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation OB := (@metric_open_ball R E).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation U := (OB (0:E) r).
Local Notation cap x s := (U `&` OB x s).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : E -> HT))).
Local Notation sq F L := (fun x => (NH (F x - L))^+2).
Local Notation total G L := (fun x => \sum_(i < m) (NH (G i x - L i))^+2).

Theorem giusti_10_57_ball_gradient_campanato_gluing (delta Cb Ci : R) :
  0 < delta -> 0 <= Cb -> 0 <= Ci ->
  exists K, 0 <= K /\ forall (F : E -> H) E0 b,
    0 <= E0 -> M U F -> I U (fun x => (NH (F x))^+2) b -> b <= E0 ->
    (forall p s, NX p=r -> 0 < s -> s <= delta ->
      exists L q, I (cap p s) (sq F L) q /\ q <= Cb*E0*s^+m) ->
    (forall (z : E) outer B, 0 < outer -> OB z outer `<=` U -> 0 <= B ->
      (exists L q, I (OB z outer) (sq F L) q /\ q <= B*outer^+m) ->
      forall t, 0 < t -> t <= outer ->
        exists L q, I (OB z t) (sq F L) q /\ q <= Ci*(B+E0)*t^+m) ->
    forall z s, metric_closed_ball (0:E) r z -> 0 < s ->
      exists L q, I (cap z s) (sq F L) q /\ q <= K*E0*s^+m.
Proof.
move=> hd hCb hCi.
have [K [hK hGlue]] := @giusti_10_13_ball_campanato_gluing R n k r hr delta Cb Ci hd hCb hCi.
exists K; split=> // F E0 b hE0 hF hb hB hBd hInt.
pose G (i : 'I_m) x := if i == ord0 then F x else 0.
pose J (L : H) (i : 'I_m) := if i == ord0 then L else 0.
have hG i : M U (G i).
  rewrite /G; case: (i == ord0)=> //.
  exact: (@measurable_total_constant R E HT (mu U) (hM U) 0).
have eG L : total G (J L) = sq F L.
  apply: funext=> x.
  rewrite (bigD1 ord0) //= /G /J eqxx.
  rewrite big1 ?addr0 // => i /negPf ->.
  by rewrite subrr inner_norm0 expr0n.
have hExtract W (hWU : W `<=` U) (hWM : measure_measurable Leb W) (L : 'I_m -> H) q :
    I W (total G L) q -> exists q0, I W (sq F (L ord0)) q0 /\ q0 <= q.
  move=> hq.
  have hGW i : M W (G i).
    rewrite -(@measure_restrict_nested_subset R E Leb U W hWU).
    exact: (@measurable_function_for_restricted_measure R E HT (mu U) (hM U) W _ (hG i)).
  have hGL i := @giusti_10_39_shifted_column_measurable R E m k (mu W) (hM W) (G i) (L i) (hGW i).
  have [v [hv [_ hvQ]]] := @giusti_10_38_hessian_moment_restrict R E m k Leb hm W W
    (fun x hx => hx) hWM (fun i x => G i x-L i) q hGL hq.
  exists (v ord0); split.
  - by move: (hv ord0).2; rewrite /G eqxx.
  apply: le_trans _ hvQ.
  rewrite (bigD1 ord0) //= lerDl.
  apply: sumr_ge0=> i _.
  have h0 := @total_integral_nonnegative R E (mu W) _ _ (hM W) (fun x => sqr_ge0 _) (hv i).2.
  by rewrite lee_fin in h0.
have hI : I U (fun x => \sum_(i < m) (NH (G i x))^+2) b.
  have e0 : (fun x => \sum_(i < m) (NH (G i x))^+2) = total G (J 0).
    apply: funext=> x; apply: eq_bigr=> i _.
    by rewrite /J if_same subr0.
  have e1 : sq F 0 = (fun x => (NH (F x))^+2) by apply: funext=> x; rewrite subr0.
  by rewrite e0 eG e1.
have hBoundary p s : NX p=r -> 0 < s -> s <= delta ->
    exists L q, I (cap p s) (total G L) q /\ q <= Cb*E0*s^+m.
  move=> hp hs hsd; have [L [q [hq hQ]]] := hBd p s hp hs hsd.
  by exists (J L),q; rewrite eG.
have hInterior (z : E) outer B : 0 < outer -> OB z outer `<=` U -> 0 <= B ->
    (exists L q, I (OB z outer) (total G L) q /\ q <= B*outer^+m) ->
    forall t, 0 < t -> t <= outer ->
      exists L q, I (OB z t) (total G L) q /\ q <= Ci*(B+E0)*t^+m.
  move=> hOuter hSub hB0 [L [q [hq hQ]]] t ht htO.
  have [q0 [hq0 hqB]] := hExtract _ hSub (@elliptic_open_ball_measurable R m z outer) L q hq.
  have hSeed : exists L0 q1, I (OB z outer) (sq F L0) q1 /\ q1 <= B*outer^+m.
    by exists (L ord0),q0; split=> //; exact: le_trans hqB hQ.
  have [L0 [q1 [hq1 hqC]]] := hInt z outer B hOuter hSub hB0 hSeed t ht htO.
  by exists (J L0),q1; rewrite eG.
move=> z s hz hs.
have [L [q [hq hQ]]] := @hGlue G E0 b hE0 hG hI hB hBoundary hInterior z s hz hs.
have hUM := @elliptic_open_ball_measurable R m (0:E) r.
have hZM := @elliptic_open_ball_measurable R m z s.
have [q0 [hq0 hqB]] := hExtract (cap z s) (fun x hx => hx.1)
  (measure_measurable_intersection hm hUM hZM) L q hq.
by exists (L ord0),q0; split=> //; exact: le_trans hqB hQ.
Qed.
End BoundaryBallGradientGluing.
