(** Federer (1969), 4.1.28, p. 385:
    the unsigned single-source charts used in the implication
    (1) to (3). Exact representation is a supporting
    property of the polyhedral approximants, not a new
    assertion that every rectifiable current has one exact chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic SmoothCompactSet CurrentSpaces FlatCurrentsUP
  CurrentFlatLipschitzPushforwardUP CurrentFlatLipschitzPushforwardSealed
  CurrentMassSealed CurrentMassFiniteAlgebra OpenEuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions RectifiableCurrentCharacterisationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnsignedChart.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Source := (R_n R m).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).

(** Source for [is_unsigned_current_chart]: supporting exact
    charts for the integral polyhedral approximants in
    Federer 4.1.28(3), p. 385. The source is
    exactly R^m and its compact set is unsigned.
    The flat evidence only types the earlier image. *)
Definition is_unsigned_current_chart (T : C) : Prop :=
  exists Z : set Source,
  exists hZ : forall x, Z x -> norm_domain_interior NS Z x,
  exists A : smooth_compact_set hNS Z,
  exists hA : measure_measurable (@euclidean_lebesgue_measure R m)
    (smooth_compact_carrier A),
  exists f : Source -> X,
  exists hImage : forall x, Z x -> U (f x),
  exists hLip : @is_metric_lipschitz R (real_norm_metric_space hNS)
    (real_norm_metric_space hNX) Z f,
  exists hFlat : @is_flat_current R h2 m m Z hZ
    (@open_euclidean_characteristic_current R h2 m Z hZ
      (smooth_compact_carrier A) hA),
    @CurrentFlatLipschitzPushforward.value R h2 m n m Z U hZ hU
      f hImage (@metric_lipschitz_is_local R
        (real_norm_metric_space hNS) (real_norm_metric_space hNX) Z f hLip)
      (@open_euclidean_characteristic_current R h2 m Z hZ
        (smooth_compact_carrier A) hA) hFlat = T.

(** Source for [unsigned_current_chart_congruence]: equality
    of actual currents preserves the supporting exact
    chart property in 4.1.28, p. 385. *)
Lemma unsigned_current_chart_congruence (T S : C) :
  T=S -> is_unsigned_current_chart T -> is_unsigned_current_chart S.
Proof. by move=> <-. Qed.

(** Source for [unsigned_current_chart_flat]: the actual
    chart image is flat by the original union
    pushforward laws of 4.1.14, p. 371.
    No flat membership at the support itself is used. *)
Lemma unsigned_current_chart_flat (T : C) :
  is_unsigned_current_chart T -> @is_flat_current R h2 n m U hU T.
Proof.
move=> [Z [hZ [A [hA [f [hImage [hLip [hFlat hValue]]]]]]]].
have hResult := (@CurrentFlatLipschitzPushforward.laws R h2 m n m Z U hZ hU
  f hImage (@metric_lipschitz_is_local R
    (real_norm_metric_space hNS) (real_norm_metric_space hNX) Z f hLip)
  (@open_euclidean_characteristic_current R h2 m Z hZ
    (smooth_compact_carrier A) hA) hFlat).1.
by rewrite hValue in hResult.
Qed.

(** Source for [unsigned_current_chart_mass_approximable]: an
    exact supporting chart implies the printed approximate
    condition (3), Federer 4.1.28, p. 385.
    The zero mass of the difference is valid
    in every degree and on an empty target. *)
Lemma unsigned_current_chart_mass_approximable (T : C) :
  is_unsigned_current_chart T ->
  @is_single_chart_mass_approximable_current R h2 n m U hU T.
Proof.
move=> [Z [hZ [A [hA [f [hImage [hLip [hFlat hValue]]]]]]]] epsilon hEpsilon.
exists Z,hZ,A,hA,f,hImage,hLip,hFlat.
rewrite hValue subrr (@current_mass_zero R h2 n m U hU) lte_fin.
exact: hEpsilon.
Qed.
End UnsignedChart.
