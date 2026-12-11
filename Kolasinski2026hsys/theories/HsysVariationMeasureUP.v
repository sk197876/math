(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.2 (mr:push): the variation measure ‖T‖ of a linear functional T on
    K(R^d, W) with ‖T‖(f) < ∞ for f ∈ K(R^d)^+, where

      ‖T‖(f) = sup { T(ξ) : ξ ∈ K(R^d, W), |ξ(y)| <= f(y) for y ∈ R^d },

    the variation integral of Federer 2.5.12, p. 103, and 4.1.5, p. 349.
    First layer of the encapsulation of CONVENTIONS.md: the hypotheses
    of 3.2 ([hsys_variation_hypotheses]), the characteristic property of
    ‖T‖ ([is_hsys_variation_measure]: a Radon measure over R^d with
    ∫ f d‖T‖ = ‖T‖(f) for f ∈ K(R^d)^+, Federer 2.5.14, p. 107), its
    uniqueness, and the consequences 3.2(2) derived from the property:

      |T(ξ)| <= ∫ |ξ| d‖T‖ for ξ ∈ K(R^d, W),
      ‖T‖(R^d) = sup { T(ξ) : ξ ∈ K(R^d, W), |ξ(y)| <= 1 for y ∈ R^d }.

    The second identity is derived, as in the manuscript, from the
    functions f_j(y) = min{1, max{0, j − |y|}} of HsysPushCutoffs.v and
    Federer 2.4.7, p. 84. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  HilbertFormCompactness FiniteNormEquivalence FunctionLatticeUP
  CompactSupportFunctionUP VectorDaniellHypotheses
  OrderBoundedVectorFunctionalUP MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP RadonMeasureUP
  RealIntegralFunctionalUP RadonPositiveCompactUniqueness
  ExtendedSupremumUP ExtendedRealBoundsUP CompactContinuousVectorFields
  RealMetricBackground CharacteristicFunctionUP MeasureCharacteristicIntegral
  MeasureSplit MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  MeasureIntegralComparison ExtendedRealOrderLimit
  RealNonnegativeIntegralValueLimit.
From Kolasinski2026 Require Import HsysCompactMaps HsysPushCutoffs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section VariationMeasureUP.
Variable R : realType.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NT := (real_norm_metric_space hN).
Local Notation KP :=
  (positive_function_lattice (@compactly_supported_continuous_functions R NT)).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.
Local Notation Q := (hsys_compact_maps hNW).

(** Source for [hsys_variation_hypotheses]: Kolasiński (2026), 3.2: T
    is a linear functional on K(R^d, W) and ‖T‖(f) < ∞ for
    f ∈ K(R^d)^+, that is, the numbers T(ξ) with ξ ∈ K(R^d, W) and
    |ξ| <= f have an upper bound. *)
Record hsys_variation_hypotheses (T : (X -> W) -> R) : Prop := {
  (** Source for [hsys_variation_linear]: Kolasiński (2026), 3.2, T is
      linear on K(R^d, W). *)
  hsys_variation_linear : hsys_compact_linear hNW T;
  (** Source for [hsys_variation_finite]: Kolasiński (2026), 3.2,
      ‖T‖(f) < ∞ for f ∈ K(R^d)^+. *)
  hsys_variation_finite : forall f, KP f -> exists c : R, forall xi, Q xi ->
    (forall y, NW (xi y) <= f y) -> T xi <= c
}.

(** Source for [hsys_variation_integral]: Kolasiński (2026), 3.2, the
    number ‖T‖(f) = sup{T(ξ) : ξ ∈ K(R^d, W), |ξ(y)| <= f(y) for y}, the
    variation integral of Federer 2.5.12, p. 103 ([variation_integral]). *)
Definition hsys_variation_integral (T : (X -> W) -> R) (f : X -> R) : R :=
  variation_integral NW Q T f.

(** Source for [is_hsys_variation_measure]: Kolasiński (2026), 3.2:
    "we denote by ‖T‖ also the Radon measure over R^d associated with"
    the monotone Daniell integral ‖T‖ on K(R^d)^+; Federer 2.5.14,
    p. 107, and 4.1.5, p. 349: φ is a Radon measure over R^d with
    ∫ f dφ = ‖T‖(f) for f ∈ K(R^d)^+. *)
Definition is_hsys_variation_measure (T : (X -> W) -> R)
    (phi : set NT -> \bar R) : Prop :=
  [/\ is_measure phi, is_radon_measure phi &
    is_real_integral_functional phi KP (hsys_variation_integral T)].

(** Source for [hsys_variation_order_bounded]: the hypotheses of
    Kolasiński (2026), 3.2, are those of Federer 2.5.12(5), p. 103, in
    the form of the last paragraph of 2.5.14, p. 108
    ([is_order_bounded_vector_functional]). *)
Lemma hsys_variation_order_bounded (T : (X -> W) -> R) :
  hsys_variation_hypotheses T ->
  is_order_bounded_vector_functional NW
    (@compactly_supported_continuous_functions R NT) Q T.
Proof.
by move=> [[hadd hscale] hfin]; constructor.
Qed.

(** Source for [hsys_variation_measure_unique]: Federer 2.5.14,
    p. 107, and 2.2.5, pp. 62–63: two Radon measures with the property
    of [is_hsys_variation_measure] agree on all sets
    ([radon_positive_compact_integral_unique]); hence ‖T‖ is determined
    by T, as asserted in Kolasiński (2026), 3.2. *)
Theorem hsys_variation_measure_unique (T : (X -> W) -> R)
    (phi psi : set NT -> \bar R) :
  is_hsys_variation_measure T phi -> is_hsys_variation_measure T psi ->
  phi = psi.
Proof.
move=> [hm hr hF] [hn hs hG]; apply: funext => A.
exact: (radon_positive_compact_integral_unique hm hn hr hs hF hG).
Qed.

Variable T : (X -> W) -> R.
Hypothesis hT : hsys_variation_hypotheses T.

(** Source for [hsys_compact_norm_positive]: Federer 2.5.12(4), p. 103,
    and 4.1.5, p. 349: |ξ| ∈ K(R^d)^+ for ξ ∈ K(R^d, W). *)
Lemma hsys_compact_norm_positive (xi : X -> W) :
  Q xi -> KP (fun y => NW (xi y)).
Proof.
move=> hxi; split.
  exact: (vector_lattice_module_norm (hsys_compact_maps_module d hNW) hxi).
by move=> y; exact: real_seminorm_nonnegative hNW.1 _.
Qed.

(** Source for [hsys_variation_integral_upper]: Federer 2.5.12, p. 103:
    T(ξ) <= ‖T‖(f) whenever ξ ∈ K(R^d, W), f ∈ K(R^d)^+ and |ξ| <= f,
    since the supremum defining ‖T‖(f) is finite by 3.2. *)
Lemma hsys_variation_integral_upper (xi : X -> W) (f : X -> R) :
  KP f -> Q xi -> (forall y, NW (xi y) <= f y) ->
  T xi <= hsys_variation_integral T f.
Proof.
move=> hf hxi hle; have [c hc] := hsys_variation_finite hT hf.
apply: ub_le_sup; last by exists xi.
by exists c => _ [w [hw hwf] <-]; exact: hc.
Qed.

(** Source for [hsys_variation_integral_least]: Federer 2.5.12, p. 103:
    ‖T‖(f) <= b whenever T(ξ) <= b for every ξ ∈ K(R^d, W) with
    |ξ| <= f; the zero map belongs to the set of competitors. *)
Lemma hsys_variation_integral_least (f : X -> R) (b : R) :
  KP f -> (forall xi, Q xi -> (forall y, NW (xi y) <= f y) -> T xi <= b) ->
  hsys_variation_integral T f <= b.
Proof.
move=> hf hb; apply: ge_sup.
  exists (T (fun _ => 0)), (fun _ => 0) => //; split.
    exact: (hsys_compact_maps_zero d hNW).
  by move=> y; rewrite (real_seminorm_zero hNW.1); exact: hf.2.
by move=> _ [w [hw hwf] <-]; exact: hb.
Qed.

Variable phi : set NT -> \bar R.
Hypothesis hphi : is_hsys_variation_measure T phi.

(** Source for [hsys_3_2_2_bound]: Kolasiński (2026), 3.2(2), first
    line: |T(ξ)| <= ∫ |ξ| d‖T‖ for ξ ∈ K(R^d, W); the integral exists and
    equals ‖T‖(|ξ|). Since ‖T‖(f) = ∫ f d‖T‖ for f ∈ K(R^d)^+, we have
    T(ξ) <= ‖T‖(|ξ|), and T(−ξ) = −T(ξ). *)
Theorem hsys_3_2_2_bound (xi : X -> W) : Q xi ->
  is_measure_integral phi (real_total_integrand (fun y => NW (xi y)))
    (hsys_variation_integral T (fun y => NW (xi y)))%:E /\
  `|T xi| <= hsys_variation_integral T (fun y => NW (xi y)).
Proof.
move=> hxi; have [_ _ hF] := hphi.
have hf := hsys_compact_norm_positive hxi.
split; first exact: hF.
have hmxi : Q (fun y => - xi y).
  have e : (fun y => - xi y) = (fun y => (-1) *: xi y).
    by apply: funext => y; rewrite scaleN1r.
  by rewrite e; exact: hsys_compact_maps_scale.
rewrite ler_norml; apply/andP; split.
  rewrite lerNl -(hsys_compact_linear_opp (hsys_variation_linear hT) hxi).
  apply: hsys_variation_integral_upper => // y.
  by rewrite (real_seminorm_negate hNW.1).
exact: hsys_variation_integral_upper.
Qed.

(** Source for [hsys_3_2_2_total]: Kolasiński (2026), 3.2(2), second
    line: ‖T‖(R^d) is the supremum, in the extended real numbers, of
    the numbers T(ξ) with ξ ∈ K(R^d, W) and |ξ(y)| <= 1 for y ∈ R^d.
    The functions f_j ∈ K(R^d)^+ ([hsys_cut]) satisfy
    f_j <= f_{j+1} <= 1 and f_j(y) → 1 as j → ∞, hence
    ‖T‖(R^d) = lim ‖T‖(f_j) by Federer 2.4.7, p. 84
    ([real_nonnegative_integral_value_limit]). Since f_j <= 1, each
    ‖T‖(f_j) is at most every upper bound of the T(ξ) with |ξ| <= 1;
    conversely T(ξ) <= ∫ |ξ| d‖T‖ <= ‖T‖(R^d) for |ξ| <= 1. *)
Theorem hsys_3_2_2_total :
  is_extended_supremum
    [set T xi | xi in Q `&` [set xi | forall y, NW (xi y) <= 1]] (phi setT).
Proof.
have [hm hr hF] := hphi.
have h1 : is_measure_integral phi (real_total_integrand (fun _ : X => 1))
    (phi setT).
  have hs : is_characteristic_function [set: NT]
      (fun _ : NT => (1 : real_line_metric R)).
    by split=> // y hy; exfalso; exact: hy.
  have h := measure_characteristic_integral hm hs (measure_measurable_whole hm).
  exact: h.
have hlim : extended_order_limit
    (fun j => (hsys_variation_integral T (hsys_cut j))%:E) (phi setT).
  apply: (@real_nonnegative_integral_value_limit R NT phi hm
    (fun j => @hsys_cut R d j) (fun _ => 1)) => //.
  - by move=> j y; exact: hsys_cut_ge0.
  - by move=> j y; exact: hsys_cut_mono.
  - by move=> y; exact: hsys_cut_limit.
  - by move=> j; exact: hF _ (hsys_cut_KP j).
constructor.
  move=> _ [xi [hxi hxi1] <-].
  have hf := hsys_compact_norm_positive hxi.
  have [hi _] := hsys_3_2_2_bound hxi.
  apply: (@le_trans _ _ (hsys_variation_integral T (fun y => NW (xi y)))%:E).
    by rewrite lee_fin; exact: hsys_variation_integral_upper.
  apply: (measure_integral_monotone hm hi h1).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => y _.
  exists (NW (xi y))%:E, 1%:E.
  by split; [exact/real_total_integrand_graph |
    split; [exact/real_total_integrand_graph | rewrite lee_fin hxi1]].
move=> b hb; apply: (hsys_ereal_limit_le hlim) => j.
have hS0 : [set T xi | xi in Q `&` [set xi | forall y, NW (xi y) <= 1]]
    (T (fun _ => 0)).
  exists (fun _ => 0) => //; split; first exact: (hsys_compact_maps_zero d hNW).
  by move=> y; rewrite (real_seminorm_zero hNW.1).
case: b hb => [r||] hb; last 2 first.
- by rewrite leey.
- by have := hb _ hS0; rewrite leeNy_eq.
rewrite lee_fin; apply: hsys_variation_integral_least (hsys_cut_KP j) _.
move=> xi hxi hle; rewrite -lee_fin; apply: hb; exists xi => //; split=> // y.
exact: le_trans (hle y) (hsys_cut_le1 j y).
Qed.

End VariationMeasureUP.
