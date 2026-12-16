(** Calderón–Zygmund (1952), Chapter I. Add the integrable
    majorants of the cell errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From CalderonZygmund1952 Require Import StoppingRadii StoppingCells CellIntegrals
  GoodDensity WeightedCancellation CellCancellation CancellationTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadMajorant.
Variables (R : realType) (m : nat) (X : metricType R).
Variables (vol : set X -> \bar R) (D : R).
Hypotheses (mv : is_measure vol) (dp : 0 < D)
  (meas : forall a s, measure_measurable vol (metric_closed_ball a s))
  (volume : forall a s, 0 < s -> vol (metric_closed_ball a s) = (D*s^+m)%:E).
Variables (I : finType) (a : I -> X) (r w : I -> R) (C L : R).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).

(** Source for [cz_bad_majorant]: blueprint eq:weak:bad and
    eq:split:sum. Integrate the sum of the bounds for the
    individual cells. Keep the pointwise bounds on the whole
    observation set for both measures in the comparison. *)
Theorem cz_bad_majorant :
  0 <= C -> (forall i, 0 < r i) -> (forall i, 0 <= w i) ->
  exists (e : I -> X -> R) b,
    [ /\ int (fun x => 2*(\sum_i e i x*w i)) b,
         forall x, 0 <= 2*(\sum_i e i x*w i),
         forall i x, mdist (a i) x <= L -> C*r i <= e i x*(r i+mdist (a i) x)^+m.+1 &
         b <= (2*C*(D+2*(D*2^+m)))*(\sum_i w i) ].
Proof.
move=> cn rp wn.
have [F hf] := choice (fun i => cz_tail_majorant mv dp meas volume (a i) (rp i) L).
have [b hb] := choice hf.
pose e i x := C*F i x.
pose H i x := e i x*w i.
pose u i := C*b i*w i.
have hi i : int (H i) (u i).
  have [fi _ _ _] := hb i.
  have gi := @real_total_integral_scale R X vol mv _ _ C fi.
  have vi := @real_total_integral_scale R X vol mv _ _ (w i) gi.
  have eq : H i = (fun x => w i*(C*F i x)) by apply: funext=> x; rewrite /H /e mulrC.
  by rewrite eq /u mulrC.
exists e, (2*(\sum_i u i)); split.
- exact (@real_total_integral_scale R X vol mv _ _ 2 (cz_sum_integral mv hi)).
- move=> x; apply: mulr_ge0 (ler0n R 2) _; apply: sumr_ge0=> i _.
  have [_ nn _ _] := hb i.
  exact (mulr_ge0 (mulr_ge0 cn (nn x)) (wn i)).
- move=> i x hx; have [_ _ dom _] := hb i.
  by rewrite /e -mulrA; exact (ler_wpM2l cn (dom x hx)).
rewrite -!mulrA; apply: (ler_wpM2l (ler0n R 2)).
rewrite !big_distrr /=; apply: ler_sum=> i _.
have [_ _ _ up] := hb i.
rewrite /u -mulrA.
exact (ler_wpM2l cn (ler_wpM2r (wn i) up)).
Qed.

End BadMajorant.
