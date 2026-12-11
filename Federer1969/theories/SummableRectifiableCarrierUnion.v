(** Federer (1969), 4.1.28, p. 386:
    Bprime is the countable union of
    the integer density carriers. The
    original mass bounds make its
    Hausdorff measure finite. Reuse the
    countable rectifiable-cover operations of
    3.2.14 and the outer-measure covering
    inequality of 2.1.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RectifiableSetUP CountablyMeasureRectifiableOperations
  MeasureUP MeasureIndexedCover NonnegativeSum NonnegativeSumSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [summable_rectifiable_carrier_union]:
    the finite rectifiable carrier Bprime
    in the series proof of
    4.1.28, p. 386. Its later
    nonzero cancellation locus is a
    subset, as specified in the
    published erratum. Neither disjointness
    nor Borel representatives are imposed. *)
Theorem summable_rectifiable_carrier_union (R : realType)
    (X : metricType R) (I : choiceType) m (mu : set X -> \bar R)
    (D : set I) (B : I -> set X) (a : I -> \bar R) :
  is_measure mu -> countable D ->
  (forall i, D i -> is_measure_m_rectifiable mu m (B i)) ->
  (forall i, D i -> mu (B i) <= a i) ->
  nonnegative_sum D a < +oo ->
  is_measure_m_rectifiable mu m (\bigcup_(i in D) B i).
Proof.
move=> hMu hD hRect hBound hFinite; split.
- apply: (@countably_measure_rectifiable_countable_union R X I mu m D B hMu hD)
    => i hI; exact: (hRect i hI).1.
- have hCover := @measure_indexed_cover R X I mu hMu
    (\bigcup_(i in D) B i) D B hD (fun x hx => hx).
  apply: le_lt_trans hCover _.
  exact: le_lt_trans (nonnegative_sum_mono hBound) hFinite.
Qed.
