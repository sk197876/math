(** MK2, Lemma 7.6. Use the actual partials of the
    smooth vector solution for the scalar Poincaré and Morrey estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity NormRegularityLinearMaps
  NormBoundedLinearTopology NormClassOneUP NormClassOneLinearPostcompose
  CurrentMapDifferential DifferenceQuotientBasics
  FieldCoordinateFunctional FiniteCoordinates EuclideanCoordinateMetric
  ScalarInnerProduct RegularityJetPartials RegularityJetRecursion.
From MK2 Require Import AreaScalarDerivativeFields.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarClassicalCoordinates.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation D := (@current_map_differential R m k).
Local Notation E := (@field_coordinate_functional R k).
Variables (U : set X) (v : X -> Y).

Theorem mk2_7_6_scalar_coordinate_classical_fields :
  norm_class_all_orders GX GY U v ->
  exists (Dv : 'I_k -> X -> Hom X R^o) (H : 'I_m -> 'I_k -> X -> Hom X R^o),
    (forall j, norm_class_all_orders GX GS U (fun x => v x j) /\
      is_norm_class_one_field NX NS U (fun x => v x j) (Dv j)) /\
    (forall i j x, Dv j x (e i)=D U v x (e i) j) /\
    forall i j, norm_class_all_orders GX GS U (fun x => Dv j x (e i)) /\
      is_norm_class_one_field NX NS U (fun x => Dv j x (e i)) (H i j).
Proof.
move=> hV.
pose V j (x : X) := v x j.
pose Dv j x := hom_comp (E j) (D U v x).
have eE j y : E j y=y j by [].
have hProj j : norm_bounded_linear NY NS (E j).
  exists 1; split; first exact: ler01.
  move=> y; rewrite mul1r eE; exact: euclidean_coordinate_norm_bound.
have hClass j l : norm_class GX GS U (V j) l.
  exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U v (E j) l (hProj j) (hV l)).
have hFirst j : is_norm_class_one_field NX NS U (V j) (Dv j).
  exact: (@norm_class_one_linear_postcompose R X Y R^o NX NY NS GX GS U v (D U v) (E j)
    (current_map_differential_class_one_field (hV 1%N)) (hProj j)).
have hEq i j x : Dv j x (e i)=D U v x (e i) j by rewrite /Dv hom_compE eE.
have hSecond i j l : norm_class GX GS U (fun x => Dv j x (e i)) l.
  exact: (@mk2_7_6_scalar_derivative_evaluation R m U (V j) (Dv j) (e i) l
    (hClass j l.+1) (fun x hx => norm_class_one_differential (hFirst j) hx)).
pose J := [the finType of ('I_m * 'I_k)%type].
have [H hH] := choice (fun q : J =>
  (@norm_class_firstP R X R^o NX NS GX GS U _).1 (hSecond q.1 q.2 1%N)).
exists Dv,(fun i j => H (i,j)); split.
- by move=> j; split; [exact: hClass|exact: hFirst].
split; first exact hEq.
by move=> i j; split; [exact: hSecond|exact: (hH (i,j))].
Qed.
End ScalarClassicalCoordinates.
