(** Calderón–Zygmund (1952), Chapter I, Lemma 1, pp. 91–92.
    Finite sums and integrals of densities constant on disjoint sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellIntegrals.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation laws := (@CharacteristicFunction.laws R X).
Variable I : finType.

(** Source for [cz_sum_integral]: blueprint lem:split,
    eq:split:sum and thm:weak, eq:weak:bad. Retain the signs
    of all terms when adding the integrals. *)
Lemma cz_sum_integral (f : I -> X -> R) (b : I -> R) :
  (forall i, int (f i) (b i)) ->
  int (fun x => \sum_i f i x) (\sum_i b i).
Proof.
move=> each.
have sum := @finite_signed_real_sum_integral R X I mu mm (enum I)
  (fun i => (f i : X -> real_line_metric R)) b (fun i _ => each i).
have eqf : (fun x => \sum_(i <- enum I) f i x) = (fun x => \sum_i f i x).
  by apply: funext=> x; rewrite big_enum.
rewrite eqf big_enum in sum; exact sum.
Qed.

(** Source for [cz_constant_integral]: blueprint lem:split,
    eq:split:hQ. The constant multiplying the characteristic
    function may vanish. *)
Lemma cz_constant_integral (A : set X) (v c : R) :
  measure_measurable mu A -> mu A = v%:E ->
  int (fun x => c*chi A x) (c*v).
Proof.
move=> ma mass.
apply: (@real_total_integral_scale R X mu mm (chi A) v c).
rewrite -mass; exact: (@measure_characteristic_integral R X mu mm A _ (laws A) ma).
Qed.

Variables (F : I -> set X) (c : I -> R).
Hypothesis dis : forall i j, i <> j -> F i `&` F j = set0.
Local Notation f := (fun x => \sum_i c i * chi (F i) x).

(** Source for [cz_simple_value]: blueprint eq:split:h.
    Disjointness leaves a single term on each reference set. *)
Lemma cz_simple_value i x : F i x -> f x = c i.
Proof.
move=> ix; rewrite /= (bigD1 i) //= (characteristic_on_set (laws _) ix) mulr1.
rewrite big1 ?addr0 // => j /eqP ne.
have off : ~ F j x.
  move=> jx; have both : (F j `&` F i) x by split.
  by move: both; rewrite (dis ne).
by rewrite (characteristic_off_set (laws _) off) mulr0.
Qed.

(** Source for [cz_simple_square]: blueprint eq:weak:A2.
    The disjoint reference sets give the square as another
    finite sum of multiples of characteristic functions. *)
Lemma cz_simple_square x : (f x)^+2 = \sum_i (c i)^+2 * chi (F i) x.
Proof.
case: (pselect (exists i, F i x))=> [[i ix]|outside].
- rewrite (cz_simple_value ix) (bigD1 i) //= (characteristic_on_set (laws _) ix) mulr1.
  rewrite big1 ?addr0 // => j /eqP ne.
  have off : ~ F j x.
    move=> jx; have both : (F j `&` F i) x by split.
    by move: both; rewrite (dis ne).
  by rewrite (characteristic_off_set (laws _) off) mulr0.
have zero i : chi (F i) x = 0.
  apply: (characteristic_off_set (laws _))=> ix; apply: outside; by exists i.
by rewrite !big1 ?expr0n // => i _; rewrite zero mulr0.
Qed.

(** Source for [cz_simple_bound]: blueprint eq:split:bound.
    The same bound holds off the reference sets, where the
    sum vanishes. *)
Lemma cz_simple_bound (D : R) :
  0 <= D -> (forall i, 0 <= c i <= D) -> forall x, 0 <= f x <= D.
Proof.
move=> dn ci x; case: (pselect (exists i, F i x))=> [[i ix]|outside].
- by rewrite (cz_simple_value ix).
have zero i : chi (F i) x = 0.
  apply: (characteristic_off_set (laws _))=> ix; apply: outside; by exists i.
by rewrite /= big1 ?lexx // => i _; rewrite zero mulr0.
Qed.
End CellIntegrals.
