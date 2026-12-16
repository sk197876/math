(** Menne (2012), Lemma 5.7(8), pp. 29 and 32–33.
    The fibre infimum and the finite support supremum in
    the statement give the printed Lipschitz bounds for
    any functions satisfying those two definitions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  Hom RealMetricBackground LipschitzUP.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import Lemma57HeightStatement Lemma57ComparisonDistance Lemma57ComparisonHeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightLipschitz.
Variables (R : realType) (m k Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (m+k)).
Local Notation X := (inner_metric_space (IP (m+k))).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation Z := (inner_metric_space (IP k)).
Local Notation Real := (real_line_metric R).
Variables (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Variables (j : Hom (R_n R m) E) (jperp : Hom (R_n R k) E).
Local Notation join x y := ((j x+jperp y) : X).
Variables (base F : set Y) (C P : set X) (f : Y -> menne_multiple_point_space Z Q) (L : R).

Theorem menne2012_5_7_8_defined_heights_lipschitz (d : X -> Real) (g : Y -> Real) :
  (0 < Q)%N ->
  (forall z (x y : Y), mdist (join x z) (join y z) = mdist x y) ->
  (forall x (v w : Z), mdist (join x v) (join x w) = mdist v w) ->
  (forall x y : X, (mdist x y)^+2 = (mdist (p x : Y) (p y))^+2 + (mdist (q x : Z) (q y))^+2) ->
  (forall x, C x -> base (p x)) ->
  (forall x y, F x -> menne_qpoint_support (f x) y -> C (join x y)) ->
  is_metric_lipschitz_bound F f L ->
  menne2012_5_7_8_comparison_transport p q base P ->
  menne2012_5_7_8_fibre_distance p q C P d ->
  menne2012_5_7_8_relative_height j f jperp F d g ->
  is_metric_lipschitz_bound C d (Num.sqrt 2) /\ is_metric_lipschitz_bound F g (Num.sqrt 2*(1+L)).
Proof.
move=> Q0 horizontally vertically squares projects fibres lip_f transports distance height.
have lip_d := @menne2012_5_7_8_distance_lipschitz R m k p q base C P d squares projects transports distance.
split; first exact: lip_d.
have [g' [height' bound]] := @menne2012_5_7_8_height_lipschitz R m k Q (fun x y => join x y)
  horizontally vertically C F f d L fibres lip_f lip_d Q0.
have eq_on x : F x -> g x = g' x.
  move=> Fx; have [upper [y atom value_at]] := height x Fx.
  have [upper' [z atom' value_at']] := height' x Fx.
  apply/eqP; rewrite eq_le; apply/andP; split.
  - by rewrite -value_at; exact: upper' y atom.
  - by rewrite -value_at'; exact: upper z atom'.
split; first exact: bound.1.
by move=> x y Fx Fy; rewrite (eq_on x Fx) (eq_on y Fy); exact: bound.2.
Qed.

End ComparisonHeightLipschitz.
