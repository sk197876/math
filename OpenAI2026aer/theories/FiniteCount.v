(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Finiteness almost everywhere of the projected multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  HausdorffMeasure MeasureUP MeasureIntegralUP ExtendedRealOrderTopology
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From Federer Require Import MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
From Allard Require Import AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalLimitStationary.
From OpenAI2026aer Require Import BorelJacobian.

From Federer Require Import MeasureIntegralGraphEquivalence RealTotalCharacteristicBounds
  MeasureSummableFiniteValues SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed CharacteristicBorel MeasurableRealEmbedding
  MeasureNonnegativeLowerIntegral MeasureIntegralBounds MeasureIntegralUniqueness MeasurableFunctionUP NonnegativeSum RealMetricBackground
  EuclideanLinearJacobian.
From Allard Require Import AllardImageVarifoldMaps AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import LocalArea FibreCount.
From OpenAI2026aer Require Import ProjectionMass CountIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section FiniteCount.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation pos := (fun z : L => pt (inc z)).
Hypothesis var : allard_local_varifold V.
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation nu := (measure_pushforward p mu).
Local Notation J := (@image_bundle_jacobian R n m D).
Local Notation F := (fun z : L => p (pos z)).
Hypotheses (op : open U) (smooth : is_norm_class_one_field N N U p D).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation count := (@aer_fibre_count R X X p A c).
Hypotheses (mn : (m <= n)%N) (sheets : aer_sheets V A c).
Variable M : R.
Hypotheses (M0 : (0 < M)%R) (bound : forall z : L, (J (inc z) <= M)%R).
Variable S : set X.
Hypotheses (maps : forall x, U x -> S (p x))
  (proper : @aer_proper_on_support R n m U V p S).

(** Source for [aer_count_outside_image]: blueprint lt:jacobian,
    item:lt:jac:count. All sheets lie in U. *)
Lemma aer_count_outside_image y : ~ (p @` U) y -> count y = 0.
Proof.
move=> out; rewrite aer_fibre_count_points.
apply: nonnegative_sum_zero=> x hx.
apply: nonnegative_sum_zero=> i _.
case: ifP=> // ai; exfalso; apply: out; exists x=> //.
exact: (@aer_sheets_inside _ _ _ _ _ _ _ sheets i x (set_mem ai)).
Qed.

(** Source for [aer_count_on_compact]: blueprint lt:jacobian,
    item:lt:jac:count, last display. Finiteness of the integral
    implies finiteness of the integrand almost everywhere on C. *)
Lemma aer_count_on_compact (C : set X) :
  compact C -> C `<=` S ->
  measure_almost_everywhere H [set y | C y -> count y < +oo].
Proof.
move=> cc cs.
have bc := closed_borel_set (compact_closed (@metric_hausdorff R X) cc).
have finite := @aer_projected_mass_finite R n m U V var p S C C proper cc cs (@subset_refl X C).
have [a [_ target _]] := @aer_count_integral_finite R n m U V var p D op smooth
  A c mn sheets M M0 bound C bc finite.
have hm := @hausdorff_measure_is_measure R X m.
have ae := measure_summable_finite_almost hm (ex_intro _ a target).
apply: (measure_almost_everywhere_mono hm _ ae)=> y [t [eqt ft]] cy.
move: eqt=> /=; rewrite (characteristic_on_set (@CharacteristicFunction.laws R X C) cy) mul1e=> eqt.
by rewrite eqt -(fineK ft) ltry.
Qed.

(** Source for [aer_count_compact_images]: blueprint lt:jacobian,
    item:lt:jac:count. Exhaust the image of U by compact subsets
    of S. This also applies when S is not closed. *)
Lemma aer_count_compact_images :
  exists C : nat -> set X,
    (forall j, compact (C j) /\ C j `<=` S) /\ p @` U `<=` \bigcup_j C j.
Proof.
have [K [O [keys pieces _ cover]]] := open_set_compact_exhaustion op.
exists (fun j => p @` K j); split.
- move=> j; split; last by move=> y [x kx <-]; exact: maps ((keys j).2 _ kx).
  apply: continuous_compact (keys j).1.
  apply: continuous_in_subspaceT=> x kx.
  exact: (@aer_class_one_continuous_at R n U p D smooth x ((keys j).2 _ (set_mem kx))).
move=> y [x ux <-].
have [j _ oj] := cover x ux.
by exists j=> //; exists x=> //; exact: (pieces j).2 x oj.
Qed.
(** Source for [aer_count_finite_ae]: blueprint lt:jacobian,
    item:lt:jac:count. Take the intersection of the sets of full
    measure furnished by the compact images. *)
Theorem aer_count_finite_ae :
  measure_almost_everywhere H [set y | count y < +oo].
Proof.
have [C [keys cover]] := aer_count_compact_images.
have hm := @hausdorff_measure_is_measure R X m.
pose Q j := [set y | C j y -> count y < +oo]%classic.
have each j : measure_almost_everywhere H (Q j) :=
  aer_count_on_compact (keys j).1 (keys j).2.
have ae := @measure_almost_everywhere_countable R X (Choice.clone nat _) H hm setT Q
  (countableP [set: nat]) (fun j _ => each j).
apply: (measure_almost_everywhere_mono hm _ ae)=> y good.
case: (pselect ((p @` U) y))=> hy.
- by have [j _ cy] := cover y hy; exact: good j I cy.
by rewrite /= (aer_count_outside_image hy) ltry.
Qed.

(** Source for [aer_count_natural_ae]: blueprint lt:jacobian,
    item:lt:jac:count. The natural number can be zero. *)
Theorem aer_count_natural_ae :
  measure_almost_everywhere H [set y | exists d : nat, count y = (d%:R : R)%:E].
Proof.
apply: (measure_almost_everywhere_mono (@hausdorff_measure_is_measure R X m) _
  aer_count_finite_ae)=> y hy.
exact: (aer_fibre_count_integer (aer_coefficients_positive sheets) hy).
Qed.
End FiniteCount.
