(** Menne (2012), Lemma 3.14(5)(6), p. 17. These
    assertions are 3.15(4)(5) of Menne (2010), with
    Y identified with X_1. The fibre multiplicities
    determine the comparison function on X_1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom CoveringFamilyUP MetricClosedBalls MetricDensities MeasureSupport PartialFunctionUP
  PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionExtensionality
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions TangentConeUP MetricSubsetBackground
  MeasureApproximateLimitUP CenteredBallRelations RealMetricBackground.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardCompactnessStatement
  AllardVarifolds AllardLocalVarifolds.
From Menne2010 Require Import MultiplePoints MatchingMetric MultiplePointOrderRigidity ApproximationStatement
  AffineMultiplePoints.
From Menne2012 Require Import Lemma57Statement Approximation315Function Approximation315Null.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Lemma314HeightTransfer.
Variables (R : realType) (m k Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (m+k)).
Local Notation X := (inner_metric_space (IP (m+k))).
Local Notation Y0 := (inner_metric_space (IP m)).
Local Notation Z := (inner_metric_space (IP k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation N := (inner_norm (IP (m+k))).
Variables (T : projection_grassmann R (m+k) m)
  (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Hypothesis projections : menne_3_14_projections T p q.
Local Notation P := (set_val T : Hom E E).
Variables (mu : set X -> \bar R) (A H : set X) (r lambda L delta4 : R) (h : \bar R).
Local Notation Y := (menne_3_15_Y mu p A Q 0 r).
Local Notation X1 := (menne2012_X1 mu p A r Q).
Local Notation f315 := (menne_3_15_f mu p q A Q).
Variable f : Y0 -> menne_multiple_point_space Z Q.
Local Notation projected F := ((p : X -> Y0) @^-1` F).
Local Notation graph F f := (menne_qvalued_graph F f).
Local Notation height x := ((inner_norm (IP k) (q x))%:E <= h-(delta4*r)%:E)%E.
Local Notation point H F :=
  (forall z, H z -> forall y, F y -> metric_closed_ball (p z : Y0) (lambda*r) y ->
    exists2 x, A x /\ p x = y &
      (exists a : nat, (0 < a)%N /\ partial_function_graph (metric_density m mu) x (a%:R)%:E) /\
      N ((x-z)-P (x-z)) <= L*N (P (x-z))).

Lemma menne2012_f_requirement_unique :
  menne2012_f_requirement mu p q A r f -> forall y, X1 y -> f315 y = f y.
Proof.
move=> requirement y hy.
have Yy : Y y by rewrite menne_3_15_Y_X1.
apply: (@menne_multiple_point_multiplicity_antisymmetric R Z Q)=> v.
case: (posnP (menne_multiplicity (f315 y) v))=> [->|v0]; first exact: leq0n.
have [x ax qx] := menne_3_15_f_support Yy v0.
have hd := @menne_3_15_f_requirement R m k mu p q A Q T projections r y x hy ax.
have hd' := requirement y x hy ax.
have same := partial_function_single_valued hd hd'.
rewrite qx in same.
by case: same=> /eqP; rewrite eqr_nat=> /eqP ->.
Qed.

Theorem menne2012_3_14_5_6_of_3_15 :
  menne2012_f_requirement mu p q A r f ->
  (forall z, H z -> height z) -> point H Y ->
  (forall z, A z -> measure_support mu z -> (0 < upper_metric_density m mu z)%E -> H z) ->
  [set (p z, q z) | z in H `&` projected Y] = graph Y f315 ->
  Leb (closure Y `\` Y) = 0%E -> mu (H `&` projected (closure Y `\` Y)) = 0%E ->
  [ /\ (forall z, H z -> height z), point H X1,
    (forall z, A z -> measure_support mu z -> (0 < upper_metric_density m mu z)%E -> H z),
    [set (p z, q z) | z in H `&` projected X1] = graph X1 f &
    (Leb (closure X1 `\` X1) + mu (H `&` projected (closure X1 `\` X1)))%E = 0%E ].
Proof.
move=> requirement bound near A_H plane_graph null_base null_lift.
have Y_E := @menne_3_15_Y_X1 R m k mu p A Q r.
rewrite Y_E in near plane_graph null_base null_lift.
split=> //; last by rewrite null_base null_lift add0e.
rewrite plane_graph; apply/seteqP; split=> [z [z1 atom]|z [z1 atom]]; split=> //.
- by rewrite -(menne2012_f_requirement_unique requirement z1).
- by rewrite (menne2012_f_requirement_unique requirement z1).
Qed.

(** Menne (2012), 3.14(3)(4), p. 17. On X_1 the fibre
    requirement determines the same function as in the proof of
    Menne (2010), 3.15. The graph identity puts every graph point
    in H, where the tangent conclusion applies. *)
Theorem menne2012_3_14_lipschitz_tangent_of_canonical_fibres :
  menne2012_f_requirement mu p q A r f ->
  menne2012_lipschitz_bound Y f315 L ->
  [set (p z, q z) | z in H `&` projected Y] = graph Y f315 ->
  measure_almost_everywhere_on Leb Y [set y |
    exists (values : 'I_Q -> R_n R k) (linear : 'I_Q -> Hom (R_n R m) (R_n R k)),
      let g := menne_affine_multiple_point values linear in
      (menne_approximate_affine_model Y f315 y g /\
        (forall (v : 'I_Q -> R_n R k) (D : 'I_Q -> Hom (R_n R m) (R_n R k)),
          (forall z, menne_affine_multiple_point v D z = g z) -> menne_equal_base_linear_parts v D)) /\
      forall x, H x -> p x = y -> exists S : projection_grassmann R (m+k) m,
        partial_function_graph (@approximate_tangent_plane R (m+k) m mu) x S /\
        [set (p z, q z) | z in range (set_val S : Hom E E)] =
          norm_tangent_cone (@menne_join_norm R m k)
            (menne_qvalued_graph setT (fun z => g (z-y))) (y,q x)] ->
  menne2012_lipschitz_bound X1 f L /\ menne2012_tangent_property mu p q X1 f.
Proof.
move=> requirement lip graph_H tangents.
have Y_E := @menne_3_15_Y_X1 R m k mu p A Q r.
have agree y (Yy : X1 y) : f315 y = f y := menne2012_f_requirement_unique requirement Yy.
rewrite Y_E in lip graph_H tangents.
split.
- by move=> y z Yy Yz; rewrite -(agree y Yy) -(agree z Yz); exact: lip.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (@euclidean_lebesgue_is_measure R m) _
  ((measure_almost_everywhere_on_implication _ _ _).1 tangents)).
move=> y at_y Yy; have [values [linear [[model strong] approximate_tangent]]] := at_y Yy.
pose g := menne_affine_multiple_point values linear.
have quotient : menne_affine_remainder_quotient X1 f315 y g = menne_affine_remainder_quotient X1 f y g.
  apply: partial_function_graph_extensionality=> x z.
  change ((X1 x /\ x != y) /\ menne_matching_distance (f315 x) (g (x-y))/inner_norm (IP m) (x-y) = z <->
          (X1 x /\ x != y) /\ menne_matching_distance (f x) (g (x-y))/inner_norm (IP m) (x-y) = z).
  case: (pselect (X1 x))=> [Xx | outside].
  - by rewrite (agree x Xx).
  - split.
    + by move=> [[Xx _] _]; exfalso; exact: outside Xx.
    + by move=> [[Xx _] _]; exfalso; exact: outside Xx.
exists values, linear; split.
- split; last exact: strong.
  split; first exact: Yy.
  change (is_measure_approximate_limit Leb (@centered_closed_ball_relation R Y0)
    (menne_affine_remainder_quotient X1 f y g) y (0 : real_line_metric R)).
  rewrite -quotient; exact: model.2.
- move=> x px support_qx.
  have on_graph : graph X1 f315 (y,q x) by rewrite /menne_qvalued_graph /mkset /= (agree y Yy); split.
  rewrite -graph_H in on_graph.
  have [z [Hz _] pair_eq] := on_graph.
  have [pz qz] := pair_eq.
  have same := menne_fibre_injective projections (etrans pz (esym px)) qz.
  subst z; exact: approximate_tangent x Hz px.
Qed.

End Lemma314HeightTransfer.

Section Lemma314ExceptionalFibre.
Variables (R : realType) (m k Q : nat).
Local Notation E := (R_n R (m+k)).
Local Notation IP := (@euclidean_inner_productP R (m+k)).
Local Notation X := (inner_metric_space IP).
Variable p : Hom E (R_n R m).
Variables (U A : set X)
  (V : set (@metric_subset R (grassmann_bundle R (m+k) m)
    (@grassmann_bundle_point R (m+k) m @^-1` U)) -> \bar R).
Local Notation mu := (local_varifold_weight V).

(** Menne (2012), 3.14(1), p. 17. The exceptional set is the
    set N in the proof of Menne (2010), 3.15(1)(2), at centre zero. *)
Lemma menne2012_3_14_exceptional_set (r : R) :
  @menne_3_15_N R m k p U V A Q 0 r = menne2012_N mu p A r Q.
Proof.
rewrite /menne_3_15_N menne_3_15_Y_X1 /menne_3_15_Z /menne2012_N /menne2012_X2.
by rewrite -hom_as_linearE linear0.
Qed.

End Lemma314ExceptionalFibre.
