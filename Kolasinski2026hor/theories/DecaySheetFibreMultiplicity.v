(** Kolasiński, Lemma 9.15. Count the differentiability sheets
    at an ambient point by counting the active indices at its base
    point with the prescribed normal coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanRectangularAdjoint MeasureUP MeasureBasic CountingMeasure PartialFunctionUP
  MetricDensities.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From Menne2012 Require Import NaturalDensityStrata.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecaySheetCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetFibreMultiplicity.
Variables (R : realType) (k l Q : nat) (I : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation M := (menne_multiple_point_space (X l) Q).
Local Notation count := (@counting_measure R I).
Variable mu : set (X n) -> \bar R.
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X n)) (f : X k -> M).
Variables (B D : I -> set (X k)) (u : I -> X k -> X l).
Local Notation X0 := (mk2_8_2_X mu p A Q).
Local Notation G a := (fun x : X k => (j x+i (u a x):X n)).
Local Notation Ni a := (G a @` D a).
Local Notation sheet_count z := (count [set a | Ni a z]).
Local Notation multiplicity x y := ((menne_multiplicity (f x) y)%:R%:E).
Local Notation theta := (@metric_density R (X n) k mu).

Lemma mk2_9_15_sheet_fibre_indices z :
  mk2_8_2_projections T p q ->
  [set a | Ni a z] = [set a | D a (p z) /\ u a (p z) = q z].
Proof.
move=> frame.
have [_ [_ [_ [decomposition [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
apply/seteqP; split=> a.
- move=> [x Dx <-].
  by rewrite (linD (hom_linear p)) (linD (hom_linear q)) pj qi pi0 qj0 addr0 add0r.
- move=> [Dx value].
  exists (p z); first exact Dx.
  by rewrite value -decomposition.
Qed.

Theorem mk2_9_15_sheet_fibre_multiplicity z :
  mk2_8_2_projections T p q -> mk2_8_2_f_requirement mu p q A f ->
  (forall x y, X0 x -> count [set a | B a x /\ u a x = y] = multiplicity x y) ->
  (forall a, D a `<=` B a) -> A z -> X0 (p z) ->
  exists v, partial_function_graph theta z v /\ (sheet_count z <= v)%E /\
    ((forall a, B a (p z) -> D a (p z)) -> sheet_count z = v).
Proof.
move=> frame fitting counts subset_D Az Xz.
have value := fitting (p z) z Xz (conj Az erefl).
exists (multiplicity (p z) (q z)); split; first exact value.
rewrite (mk2_9_15_sheet_fibre_indices z frame) -(counts (p z) (q z) Xz).
split.
- apply: (measure_mono (counting_measure_is_measure R I))=> a [Dz same].
  by split; first exact: subset_D a _ Dz.
move=> complete; congr (count _).
apply/seteqP; split=> a [member same]; split=> //.
- exact: subset_D a _ member.
exact: complete a member.
Qed.

End DecaySheetFibreMultiplicity.
