(** Kolasiński, Lemma 9.20. A fibre on the good base which is
    absent from the coincidence set contains a point with positive
    integer density strictly smaller than Q. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MetricDensities PartialFunctionUP NonnegativeSum NonnegativeSumSupport.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import Lemma57Statement MultiplePointAverage.
From MK2 Require Import Section8LemmaSetting Section8GradientL2.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCoincidenceFibre.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation P := (menne_multiple_point_space (X l) Q).
Variables (mu : set (X n) -> \bar R) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (f : E k -> P) (g : E k -> E l).
Local Notation good := (@mk2_8_2_X R k l mu p A Q).
Local Notation Y := (good `&` [set x : X k | f x = menne_repeated_point Q (g x : X l)]).
Local Notation fibre x := (menne2012_fibre p A x).
Local Notation upper := (@upper_metric_density R (X n) k mu).

Local Lemma repeated_of_multiplicity (a : P) (y : X l) :
  menne_multiplicity a y = Q -> a = menne_repeated_point Q y.
Proof.
have [b <-] := menne_qpoint_tuple_exists a.
move=> full.
have count_y : count_mem y b = size b by rewrite size_tuple.
have /allP all_y : all (pred1 y) b by rewrite all_count count_y.
congr (menne_qpoint_of_tuple _); apply: eq_from_tnth=> i.
rewrite tnth_mktuple; apply/eqP.
exact: all_y _ (mem_tnth _ _).
Qed.

Theorem mk2_9_20_noncoincident_fibre (x : X k) :
  (0 < Q)%N -> mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement good f g ->
  good x -> ~ Y x ->
  exists z j, fibre x z /\ (0 < j < Q)%N /\
    partial_function_graph (metric_density k mu) z (j%:R : R)%:E.
Proof.
move=> Q0 f_req g_req good_x outside.
have [_ [total natural]] := good_x.
have [z [at_z positive]] : exists z, fibre x z /\ (0 < upper z)%E.
  case: (pselect (exists z, fibre x z /\ (0 < upper z)%E))=> // none.
  have zero : nonnegative_sum (fibre x) upper = 0%E.
    apply: nonnegative_sum_zero=> z at_z.
    have [j graph_j] := natural z at_z.
    case: (posnP j)=> j0.
    - by rewrite graph_j.1 j0.
    exfalso; apply: none; exists z; split=> //.
    rewrite graph_j.1; change (is_true ((0:R)%:E < (j%:R : R)%:E)%E).
    by rewrite lte_fin ltr0n.
  rewrite total in zero.
  have zero_Q : (Q%:R : R) = 0 := EFin_inj zero.
  by move: Q0; rewrite lt0n -(@pnatr_eq0 R) zero_Q eqxx.
have [j graph_j] := natural z at_z.
have j0 : (0 < j)%N.
  rewrite graph_j.1 in positive.
  change (is_true ((0:R)%:E < (j%:R : R)%:E)%E) in positive.
  by move: positive; rewrite lte_fin ltr0n.
have j_Q := nonnegative_sum_term upper at_z.
rewrite graph_j.1 total lee_fin ler_nat in j_Q.
have j_lt : (j < Q)%N.
  rewrite ltn_neqAle j_Q andbT; apply/eqP=> same.
  have [density _] := f_req x z good_x at_z.
  rewrite graph_j.1 same in density.
  have full : menne_multiplicity (f x) (q z : X l) = Q.
    apply/eqP; rewrite -(@eqr_nat R); apply/eqP.
    exact: (EFin_inj (esym density)).
  have repeated := repeated_of_multiplicity full.
  have average := g_req.1 x good_x.
  rewrite repeated (menne_multiple_point_average_repeated _ Q0) in average.
  apply: outside; split; first exact good_x.
  change (f x = menne_repeated_point Q (g x : X l)).
  by rewrite average.
exists z, j; split; first exact at_z.
by split; first rewrite j0 j_lt.
Qed.

End DecayCoincidenceFibre.
