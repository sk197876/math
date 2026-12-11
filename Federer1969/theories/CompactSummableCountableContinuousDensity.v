(** Federer (1969), 4.1.29, p. 387, separability assertion:
    combine the original compact continuous L1 density with a single
    countable net on each carrier of a compact exhaustion. The
    resulting family consists of actual Omega fields. Approximation
    may enlarge the original compact support inside the domain;
    no false same-carrier continuous-density assertion is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric LinearBasis
  FiniteNormMetricPolish VectorDaniellHypotheses PartialFunctionBasic
  CompactSupportFunctionUP CompactContinuousVectorFields
  CompactContinuousLoneDensity CompactSummableFieldSealed
  CompactSummableFieldLaws CompactSummableFieldIntegral
  CompactSummableFieldContinuous CompactSummableFieldFinitePrefix
  CompactSummableCompactCoordinateApproximation RadonMeasureUP
  RadonCompactScalarIntegral MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CountableContinuousDensity.
Variable R : realType.
Variable X : metricType R.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hr : is_radon_measure mu.
Variable d : nat.
Variable e : 'I_d -> V.
Hypothesis he : is_basis e.
Variable K : nat -> set X.
Hypothesis hCompact : forall j, @compact X (K j).
Hypothesis hCofinal : forall C : set X, @compact X C ->
  exists j, C `<=` K j.
Local Notation W := (@CompactSummableField.space R X V N hN mu hm).
Local Notation value := (@compact_summable_field_value R X V N hN mu hm).
Local Notation size := (@compact_summable_field_size R X V N hN mu hm).

(** Source for [compact_summable_countable_continuous_density]:
    one countable L1-dense family of actual compact continuous Omega
    fields, supporting the separability assertion of 4.1.29, p. 387.
    For the original open Euclidean domain the preceding compact
    exhaustion supplies hCompact and hCofinal. No finite total
    measure, common compact support or quotient equality is assumed. *)
Theorem compact_summable_countable_continuous_density :
  exists D : set W, countable D /\
    (forall g, D g -> continuous (value g : X -> real_norm_metric_space hN)) /\
    forall f : W, forall epsilon : R, 0<epsilon ->
      exists g, D g /\ size (f-g)<epsilon.
Proof.
pose Q (j : nat) : set W := [set f |
  continuous (value f : X -> real_norm_metric_space hN) /\
  forall x, ~K j x -> value f x= 0].
have hNets (j : nat) : exists A : set W, countable A /\ A `<=` Q j /\
    forall f, Q j f -> forall delta : R, 0<delta ->
      exists g, A g /\ size (f-g)<delta.
  exact: (@compact_summable_compact_coordinate_approximation R X V N hN mu hm hr
    d e he (K j) (@hCompact j)).
pose A (j : nat) := projT1 (cid (@hNets j)).
have hA j := projT2 (cid (@hNets j)).
pose D := \bigcup_j A j.
exists D; split.
- exact: (bigcup_countable (countableP setT) (fun j _ => (@hA j).1)).
split.
- move=> g [j _ hg]; exact: ((@hA j).2.1 g hg).1.
move=> f epsilon hEpsilon.
have hHalf : 0<epsilon/2 by rewrite divr_gt0 // ltr0n.
have hSep : is_separable_normed_space hN := @finite_norm_metric_separable R V N hN
  d e he.
have hDense := @compact_continuous_vector_lone_dense R X V N hN hSep mu hm hr
  (@radon_positive_compact_integral R X mu hm hr)
  (@radon_positive_compact_integral_laws R X mu hm hr) (value f)
  (@compact_summable_field_lone R X V N hN mu hm f).
have [w [a [hW [hIntegral hError]]]] := hDense (epsilon/2) hHalf.
have [g0 hValues] := @compact_summable_continuous_field_representative R X V N hN
  hSep mu hm hr w hW.
have hActual := @compact_summable_field_size_integral R X V N hN mu hm (f-g0).
rewrite compact_summable_field_value_subtract hValues in hActual.
have hFirst : size (f-g0)=a := EFin_inj (measure_integral_unique hActual hIntegral).
have [j hInside] := @hCofinal (@real_function_support R X (fun x => N (w x))) hW.2.
have hQ : Q j g0.
  split; first by rewrite hValues; exact: hW.1.
  move=> x hx; rewrite hValues.
  apply: (@compact_continuous_vector_zero_off_norm_support R X V N hN w x).
  move=> hSupport; exact: hx (@hInside x hSupport).
have [g [hg hClose]] := (@hA j).2.2 g0 hQ (epsilon/2) hHalf.
have hTriangle := @real_seminorm_triangle R W size
  (@compact_summable_field_size_seminorm R X V N hN mu hm) (f-g0) (g0-g).
have hDifference : (f-g0)+(g0-g)=f-g by rewrite addrA subrK.
rewrite hDifference hFirst in hTriangle.
have hSum := ltrD hError hClose; rewrite -splitr in hSum.
exists g; split; first by exists j.
exact: (le_lt_trans hTriangle hSum).
Qed.
End CountableContinuousDensity.
