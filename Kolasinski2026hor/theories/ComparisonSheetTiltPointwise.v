(** Kolasiński, Lemma 9.3. Apply the differential graph estimate
    at each active sheet. Sum its squares and compare the affine slope
    to the rescaled tilt on the fibre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanHomOperator HomSpaceTopology EuclideanRectangularAdjoint FiniteCoordinates.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import AffineMetricSlope.
From MK2 Require Import Section8LemmaSetting ComparisonSheetSlope ComparisonSheetTiltThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetTiltPointwise.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation GA := (projection_grassmann R n k).
Local Notation project P := (set_val P : Hom (E n) (E n)).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation slope := (@euclidean_operator_norm R k l).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph D := (j+hom_comp i D).
Variables (M : GA) (S : 'I_Q -> GA) (V : Hom (E k) (E l)) (D : 'I_Q -> Hom (E k) (E l)).
Variable b : 'I_Q -> E l.
Local Notation gap a := (onorm (project (S a)-project M)).
Local Notation affine_slope := (fine (menne_affine_metric_slope b (fun a => D a-V) (0:E k))).

Theorem mk2_9_3_sheet_sum_and_fibre_tilt :
  mk2_8_2_projections T p q -> (0 < Q)%N -> slope V <= 1/2 ->
  (forall z, project M z = z <-> range (graph V) z) ->
  (forall a, slope (D a) <= 1/2 /\ (forall z, project (S a) z = z <-> range (graph (D a)) z)) ->
  \sum_a (slope (D a-V))^+2 <= 2*\sum_a (gap a)^+2 /\
    forall r, 0 < r -> r < affine_slope -> exists a, r < Num.sqrt (2*Q%:R)*gap a.
Proof.
move=> frame Q0 small_V graph_V sheets.
have individual a := @mk2_9_3_comparison_sheet_slope R k l T p q (S a) M (D a) V
  frame (sheets a).2 graph_V (sheets a).1 small_V.
split.
- rewrite big_distrr; apply: ler_sum=> a _; exact: individual.
move=> r r0 above.
exact: (@mk2_9_3_affine_tilt_threshold R k l Q b (fun a => D a-V) (fun a => gap a) r Q0 r0
  (fun a => @hom_operator_norm_nonnegative R (E n) (E n) _ _ (IP n) (IP n) n _ (@coordinate_basisP R n) _)
  individual above).
Qed.

End ComparisonSheetTiltPointwise.
