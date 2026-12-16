(** Kolasiński, Lemma 9.15. The raw sheets cover the full carrier.
    Removing their nondifferentiability sets changes the carrier
    by a Hausdorff-null set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanRectangularAdjoint EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  MeasureUP MeasureBasic MeasureAlmostBasic HausdorffMeasure CountingMeasure NullLipschitzArea LipschitzUP.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric.
From MK2 Require Import Section8LemmaSetting DecaySheetCarrier DecayComparisonFrame DecaySheetRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetUnion.
Variables (R : realType) (k l Q : nat) (I : countType).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Local Notation count := (@counting_measure R I).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X k)) (f : X k -> MP).
Variables (B D : I -> set (X k)) (u : I -> X k -> X l).
Local Notation N := (@mk2_9_15_sheet_carrier R k l Q p q A f).
Local Notation G a := (fun x : X k => (j x+i (u a x):X n)).
Local Notation base := (fun z : X n => (p z : X k)).

Theorem mk2_9_15_sheet_carrier_is_union :
  (forall a x, B a x -> A x /\ menne_qpoint_support (f x) (u a x)) ->
  (forall x y, A x -> count [set a | B a x /\ u a x = y] = (menne_multiplicity (f x) y)%:R%:E) ->
  N = \bigcup_a (G a @` B a).
Proof.
move=> charts counts; apply/seteqP; split=> z.
- move=> [x [y [Ax [atom ->]]]].
  have seen : exists a, B a x /\ u a x = y.
    apply: contrapT=> missing.
    have empty : [set a | B a x /\ u a x = y] = set0.
      by apply/seteqP; split=> a //; move=> occurrence; exfalso; apply: missing; exists a.
    have value := counts x y Ax.
    rewrite empty (measure_empty (counting_measure_is_measure R I)) in value.
    have positive : (0 < (menne_multiplicity (f x) y)%:R%:E :> \bar R)%E.
      by rewrite lte_fin ltr0n; exact atom.
    by rewrite -value ltxx in positive.
  by have [a [Bx <-]] := seen; exists a; last exists x.
- move=> [a _ [x Bx <-]].
  have [Ax atom] := charts a x Bx.
  by exists x, (u a x).
Qed.

Lemma mk2_9_15_sheet_chart_union_null (C : I -> set (X k)) (L : I -> R) :
  mk2_8_2_projections T p q -> (forall a, is_metric_lipschitz_bound setT (u a) (L a)) ->
  (forall a, Leb (C a) = 0%E) -> HK (\bigcup_a (G a @` C a)) = 0%E.
Proof.
move=> frame lips null.
apply: (measure_null_countable_union (@hausdorff_measure_is_measure R (X n) k) (countableP _))=> a _.
apply: (null_hausdorff_lipschitz_image (mk2_9_15_sheet_chart_bound frame (lips a))).
by rewrite (euclidean_hausdorff_spherical_lebesgue (C a)).1 null.
Qed.

Theorem mk2_9_15_sheet_carrier_null_deficit (L : I -> R) :
  mk2_8_2_projections T p q -> (forall a, is_metric_lipschitz_bound setT (u a) (L a)) ->
  N = \bigcup_a (G a @` B a) -> (forall a, Leb (B a `\` D a) = 0%E) ->
  HK (N `\` (\bigcup_a (G a @` D a))) = 0%E.
Proof.
move=> frame lips carrier null.
have zero := mk2_9_15_sheet_chart_union_null frame lips null.
apply: (measure_null_subset (@hausdorff_measure_is_measure R (X n) k) _ zero).
rewrite carrier; move=> z [[a _ [x Bx <-]] missing].
exists a=> //; exists x=> //; split; first exact Bx.
by move=> Dx; apply: missing; exists a; last exists x.
Qed.

Theorem mk2_9_15_sheet_carrier_above_null (L : I -> R) (Z : set (X k)) :
  mk2_8_2_projections T p q -> (forall a, is_metric_lipschitz_bound setT (u a) (L a)) ->
  N = \bigcup_a (G a @` B a) -> Leb Z = 0%E -> HK (N `&` base @^-1` Z) = 0%E.
Proof.
move=> frame lips carrier null.
have zero := mk2_9_15_sheet_chart_union_null frame lips (fun _ => null).
apply: (measure_null_subset (@hausdorff_measure_is_measure R (X n) k) _ zero).
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
rewrite carrier; move=> z [[a _ [x _ <-]] Zx].
exists a=> //; exists x=> //.
change (Z (p (G a x))) in Zx.
by move: Zx; rewrite (linD (hom_linear p)) pj pi0 addr0.
Qed.

End DecaySheetUnion.
