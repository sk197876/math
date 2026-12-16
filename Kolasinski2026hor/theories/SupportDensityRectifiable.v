(** Kolasiński, Corollary 10.14. Integrality gives countable
    Hausdorff rectifiability of the positive-integer density
    carrier. Local finiteness follows from the same weight comparison. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure NonnegativeSum
  MetricClosedBalls EuclideanClosedBallCompact RectifiableSetUP CountablyMeasureRectifiableOperations.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardRectifiableSeries
  AllardRectifiableStructure AllardRectifiableSum AllardTangentMeasurability AllardCompactnessStatement AllardLocalVarifolds AllardLocalIntegralCut
  AllardLocalIntegralDensity AllardLocalVarifoldOpenRestriction AllardLocalFirstVariation AllardMonotonicityLemma AllardMonotonicityDensity.
From MK2 Require Import SupportDensityCarrier SupportDensityMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SupportDensityRectifiable.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation rect F := (is_countably_measure_m_rectifiable H m F).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation A := (@mk2_support_density_carrier R n m U V).

Theorem mk2_10_14_integral_density_carrier_rectifiable :
  open U -> is_local_integral_varifold V -> rect A.
Proof.
move=> open_U integral_V.
have H_measure := @hausdorff_measure_is_measure R X m.
have [bound _] := mk2_10_7_integral_density_measure_comparison open_U integral_V.
have [K [O [compact_K open_O _ exhaust]]] := @open_set_compact_exhaustion R n U open_U.
have rect_pieces (D : set X) : @is_locally_rectifiable_set R n m D -> rect D.
  move=> [_ local_D].
  pose B j := @metric_closed_ball R X 0 (j%:R).
  have equal : D = \bigcup_j (D `&` B j).
    apply/seteqP; split=> x; last by move=> [j _ [Dx _]].
    move=> Dx; have [j x_B] := @closed_ball_cover R n x.
    by exists j; split.
  rewrite equal; apply: (@countably_measure_rectifiable_countable_union R X nat H m setT _ H_measure
    (countableP _))=> j _.
  exact: (local_D (B j) (@euclidean_closed_metric_ball_compact R n 0 j%:R)).1.
have equal : A = \bigcup_j (A `&` O j).
  apply/seteqP; split=> x; last by move=> [j _ [Ax _]].
  move=> Ax; have [j _ Ox] := exhaust x Ax.1.2.
  by exists j; split.
rewrite equal; apply: (@countably_measure_rectifiable_countable_union R X nat H m setT _ H_measure
  (countableP _))=> j _.
pose W := @allard_local_base_cut R n m U V (K j).
have integral_W : is_integral_varifold W := allard_local_integral_cut open_U (compact_K j).1 (compact_K j).2 integral_V.
have [c [E [_ local_E _ formula _]]] := rectifiable_weight_representation (integral_varifold_rectifiable integral_W).
pose D := \bigcup_i E i.
pose Z := (A `&` O j) `\` D.
have zero_W : varifold_weight W Z = 0%E.
  rewrite formula /rectifiable_sum_measure.
  have values : (fun i => ((c i)%:E * H (E i `&` Z))%E) = (fun _ => 0%E).
    apply: funext=> i.
    have empty : E i `&` Z = set0.
      by apply/seteqP; split=> [x [x_E [_ outside]]|x []]; apply: outside; exists i.
    by rewrite empty (measure_empty H_measure) mule0.
  by rewrite values nonnegative_sum_zero.
have Z_in : Z `<=` K j by move=> x [[_ Ox] _]; exact: (open_O j).2 x Ox.
have zero_mu : mu Z = 0%E.
  by rewrite -(@local_varifold_weight_base_cut R n m U V (K j) Z Z_in).
have null : H Z = 0%E.
  have h := bound Z.
  have same : A `&` Z = Z by apply/seteqP; split=> [x [_ Zx]|x Zx]; first exact Zx; split=> //; exact: Zx.1.1.
  rewrite same zero_mu in h; apply/le_anti/andP; split=> //; exact: measure_nonnegative H_measure _.
have rect_D : rect D.
  exact: (@countably_measure_rectifiable_countable_union R X nat H m setT E H_measure
    (countableP _) (fun i _ => rect_pieces (E i) (local_E i))).
have [_ [C [rect_C covers_D]]] := rect_D.
split; first exact H_measure.
exists C; split; first exact rect_C.
apply: (measure_null_subset H_measure _ (measure_null_union H_measure null covers_D))=> x [inside outside].
by case: (pselect (D x))=> Dx; [right|left]; split.
Qed.

Theorem mk2_10_14_integral_density_carrier_locally_finite :
  open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U = 0%E ->
  forall K, compact K -> K `<=` U -> (H (A `&` K) < +oo)%E.
Proof.
move=> open_U integral_V stationary K compact_K K_U.
have [dominated _] := mk2_10_7_integral_density_measure_comparison open_U integral_V.
apply: le_lt_trans (dominated K) _.
apply: (allard_local_weight_compact_finite open_U integral_V.1 _ compact_K K_U).
move=> C _ C_U.
by rewrite (allard_stationary_local_zero integral_V.1 stationary C_U) ltey.
Qed.

End SupportDensityRectifiable.
