(** Kolasiński, Lemma 9.15. The carrier of the canonical multiple
    point map consists exactly of the points of positive density
    in the good fibres. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanRectangularAdjoint MeasureUP MeasureBasic PartialFunctionUP
  PartialFunctionBasic MetricDensities PositiveMetricDensityCarrier.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Approximation315Function.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecaySheetCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCanonicalCarrier.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Variable mu : set (X n) -> \bar R.
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variable A : set (X n).
Local Notation X0 := (mk2_8_2_X mu p A Q).
Local Notation f := (@menne_3_15_f R k l mu p q A Q).
Local Notation N := (@mk2_9_15_sheet_carrier R k l Q p q X0 f).
Local Notation positive := (@positive_metric_density_carrier R (X n) k mu).

Theorem mk2_9_15_canonical_sheet_carrier (r : R) (h : \bar R) :
  mk2_8_2_projections T p q -> (0 < Q)%N -> A `<=` menne_cylinder T (0:X n) r h ->
  mk2_8_2_f_requirement mu p q A f -> forall z, N z <-> A z /\ X0 (p z) /\ positive z.
Proof.
move=> frame Q0 in_cylinder fits z.
have [_ [_ [_ [decomposition [pj [qi [pi0 [qj0 _]]]]]]]] := mk2_9_2_comparison_frame frame.
have YX := @mk2_8_2_X_menne R k l mu T p q r h A Q frame in_cylinder Q0.
have in_Y x : X0 x -> @menne_3_15_Y R k l mu p A Q (0:X n) r x.
  by rewrite menne_3_15_Y_X1 -YX.
split.
- move=> [x [y [Xx [atom coords]]]].
  have px : p z = x by rewrite coords (linD (hom_linear p)) pj pi0 addr0.
  have qz : q z = y by rewrite coords (linD (hom_linear q)) qi qj0 add0r.
  have [v [Av pv] qv] := @menne_3_15_f_support R k l mu p q A Q 0 r x y (in_Y _ Xx) atom.
  have same : z = v by rewrite coords (decomposition v) pv qv.
  have Az : A z by rewrite same.
  split; first exact Az.
  split; first by rewrite px.
  exists ((menne_multiplicity (f x) y)%:R)%:E; split.
  - by rewrite -qz; exact: fits x z Xx (conj Az px).
  by rewrite lte_fin ltr0n; exact: atom.
move=> [Az [Xz [v [density positive_v]]]].
have value := fits (p z) z Xz (conj Az erefl).
have same := partial_function_single_valued density value.
have atom : menne_qpoint_support (f (p z)) (q z).
  by move: positive_v; rewrite same lte_fin ltr0n.
exists (p z), (q z); split; first exact Xz.
by split; [exact atom|exact: decomposition].
Qed.

End DecayCanonicalCarrier.
