(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    Bounded density obtained by distributing the masses uniformly
    on the disjoint reference balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From CalderonZygmund1952 Require Import StoppingRadii StoppingCells CellIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GoodDensity.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variables (mu vol : set X -> \bar R) (K : set X) (t h D : R).
Variables (I : finType) (a : I -> X) (r w : I -> R) (A : I -> set X).
Local Notation Q i := (B (a i) (r i)).
Local Notation v i := (D*(r i)^+m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).

(** Source for [cz_average]: blueprint eq:split:mean. The
    numerator comes from the partition of K and the denominator
    is the volume of the corresponding reference ball. *)
Definition cz_average i := w i / v i.

(** Source for [cz_good_density]: blueprint eq:split:h. *)
Definition cz_good_density x := \sum_i cz_average i * chi (Q i) x.

Hypotheses (tp : 0 < t) (hp : 0 < h) (dp : 0 < D)
  (cells : cz_cells mu K t h a r w A).

(** Source for [cz_average_bound]: blueprint eq:split:mean
    and eq:split:hQ. The factor eight comes from the ratio of
    successive stopping scales. *)
Lemma cz_average_bound i :
  cz_average i * v i = w i /\ 0 <= cz_average i <= (8^+m/D)*t.
Proof.
have [lo _ _] := cz_radius cells i.
have rp := lt_le_trans hp lo.
have vp := mulr_gt0 dp (exprn_gt0 m rp).
have /andP[wn we] := cz_weight_bound cells i.
rewrite /cz_average divfK ?(gt_eqF vp) //; split=> //.
rewrite divr_ge0 ?wn ?(ltW vp) //= ler_pdivrMr //.
move: we; rewrite exprMn=> we.
by rewrite [(_ / D) * t]mulrC -mulrA [(_ / D) * _]mulrA divfK ?(gt_eqF dp).
Qed.

(** Source for [cz_density_bound]: blueprint eq:split:bound. *)
Lemma cz_density_bound x : 0 <= cz_good_density x <= (8^+m/D)*t.
Proof.
have nn := mulr_ge0 (divr_ge0 (exprn_ge0 m (ler0n R 8)) (ltW dp)) (ltW tp).
exact (cz_simple_bound (@cz_disjoint _ _ _ _ _ _ _ _ _ _ _ cells) nn
  (fun i => (cz_average_bound i).2) x).
Qed.

Hypotheses (mv : is_measure vol) (meas : forall i, measure_measurable vol (Q i))
  (volume : forall i, vol (Q i) = (v i)%:E).

(** Source for [cz_average_integral]: blueprint eq:split:gQ.
    The replacement has exactly the mass of the cell. *)
Lemma cz_average_integral i :
  int (fun x => cz_average i * chi (Q i) x) (w i).
Proof.
have eq := cz_constant_integral mv (cz_average i) (meas i) (volume i).
by rewrite (cz_average_bound i).1 in eq.
Qed.

(** Source for [cz_density_integral]: blueprint eq:split:hL1.
    For a positive measure the good part preserves the mass. *)
Lemma cz_density_integral :
  int cz_good_density (\sum_i w i).
Proof.
exact (@cz_sum_integral R X vol mv I (fun i x => cz_average i * chi (Q i) x)
  w cz_average_integral).
Qed.

(** Source for [cz_density_square]: blueprint eq:weak:A2.
    Compute the integral of the square and then use the
    upper bound on the averages. *)
Theorem cz_density_square :
  exists b, int (fun x => (cz_good_density x)^+2) b /\
    b <= (8^+m/D)*t*(\sum_i w i).
Proof.
pose c i := (cz_average i)^+2.
pose F i x := c i * chi (Q i) x.
have eq : (fun x => (cz_good_density x)^+2) = (fun x => \sum_i F i x).
  apply: funext=> x; exact (cz_simple_square cz_average
    (@cz_disjoint _ _ _ _ _ _ _ _ _ _ _ cells) x).
exists (\sum_i c i * v i); split.
- rewrite eq; apply: (@cz_sum_integral R X vol mv I F _)=> i.
  exact (cz_constant_integral mv (c i) (meas i) (volume i)).
rewrite big_distrr /=; apply: ler_sum=> i _.
have [avg /andP[_ high]] := cz_average_bound i.
rewrite /c expr2 -mulrA avg.
exact (ler_wpM2r (andP (cz_weight_bound cells i)).1 high).
Qed.
End GoodDensity.
