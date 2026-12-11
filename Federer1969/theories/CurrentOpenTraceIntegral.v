(** Federer (1969), 4.1.31, p. 390:
    the actual normalized orientation is local.
    First retain exact integrals when the
    original variation is traced to an
    arbitrary open neighbourhood, not necessarily
    one containing the whole current support.
    Reuse 2.4.10 and 2.4.18, pp. 85, 90. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionPrecomposition PartialZeroExtension PartialZeroExtensionLaws
  MeasureUP MeasureRestriction MeasurePushforward MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  InjectivePushforwardIntegral InjectiveSubsetIntegralTransport OpenSubtypeTraceMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [restricted_subset_integral_inside_iff]:
    the exact local subset integral in
    2.4.10, p. 85, supporting the
    original orienting-field postscript of 4.1.31,
    p. 390. Definedness and every signed
    value are retained before ball quotients
    are formed. *)
Theorem restricted_subset_integral_inside_iff
    (R : realType) (X : choiceType) (mu : set X->\bar R)
    (hm : is_measure mu) (W A : set X)
    (f : partial_function X (extended_real_line R)) a :
  measure_measurable mu W -> A `<=` W ->
  (is_measure_subset_integral (measure_restrict mu W) A f a <->
   is_measure_subset_integral mu A f a).
Proof.
move=> hW hAW.
have hIntersection : W `&` A=A.
  apply/seteqP; split; first by move=> x [_ hx].
  by move=> x hx; split; [exact: hAW x hx|exact hx].
have hIff := @restricted_integral_zero_extension_iff R X mu hm W
  (partial_function_zero_extension (0%E : extended_real_line R) A f) a hW.
have hGraph x z :
    partial_function_graph (partial_function_zero_extension (0%E : extended_real_line R)
      W (partial_function_zero_extension (0%E : extended_real_line R) A f)) x z <->
    partial_function_graph (partial_function_zero_extension (0%E : extended_real_line R)
      A f) x z.
  by rewrite partial_zero_extension_intersection_graph hIntersection.
split=> hi.
- exact: (measure_integral_graph_equivalent hGraph (hIff.1 hi)).
- apply: hIff.2.
  exact: (measure_integral_graph_equivalent (fun x z=>iff_sym (hGraph x z)) hi).
Qed.

Section TraceIntegrals.
Variable R : realType.
Variable X : topologicalType.
Variables W U : set X.
Hypothesis hWU : W `<=` U.
Local Notation WT := [the topologicalType of set_type W].
Local Notation UT := [the topologicalType of set_type U].
Local Notation inc := (@open_subtype_inclusion X W U hWU).
Variable mu : set UT->\bar R.
Hypothesis hm : is_measure mu.
Hypothesis hWMeas : measure_measurable mu [set x : UT|W (set_val x)].
Local Notation tau := (@open_subtype_trace_measure R X W U hWU mu).

(** Source for [open_trace_integral_zero_extension_iff]:
    an integral of the actual traced
    variation is the original integral after
    zero extension, by 2.4.10 and
    2.4.18. This supports local original
    ball quotients in 4.1.31, p. 390,
    without a whole-support premise. *)
Theorem open_trace_integral_zero_extension_iff
    (f : partial_function UT (extended_real_line R)) a :
  is_measure_integral tau (partial_function_precompose inc f) a <->
  is_measure_subset_integral mu [set x : UT|W (set_val x)] f a.
Proof.
have hPush := @open_subtype_trace_pushforward R X W U hWU mu.
have hInj := @open_subtype_inclusion_injective X W U hWU.
have hTau := @open_subtype_trace_is_measure R X W U hWU mu hm.
have hImage := @injective_pushforward_integral_iff R WT UT tau hTau inc f hInj a.
rewrite hPush in hImage.
exact: iff_trans hImage
  (@restricted_integral_zero_extension_iff R UT mu hm
    [set x : UT|W (set_val x)] f a hWMeas).
Qed.

(** Source for [open_trace_image_subset_integral_iff]:
    the same actual subset integral on
    the two original open point types,
    by 2.4.18, p. 90. In
    particular, no artificial domain or value
    is assigned to a ball numerator
    in 4.1.31, p. 390. *)
Theorem open_trace_image_subset_integral_iff
    (K : set WT) (f : partial_function UT (extended_real_line R)) a :
  is_measure_subset_integral mu (inc @` K) f a <->
  is_measure_subset_integral tau K (partial_function_precompose inc f) a.
Proof.
have hPush := @open_subtype_trace_pushforward R X W U hWU mu.
have hInj := @open_subtype_inclusion_injective X W U hWU.
have hTau := @open_subtype_trace_is_measure R X W U hWU mu hm.
have hInside : inc @` K `<=` [set x : UT|W (set_val x)].
  move=> x [y hy <-]; change (W (set_val y)); exact: (set_valP y).
have hRestricted := @restricted_subset_integral_inside_iff R UT mu hm
  [set x : UT|W (set_val x)] (inc @` K) f a hWMeas hInside.
have hImage := @injective_image_subset_integral_iff R WT UT tau
  (measure_restrict mu [set x : UT|W (set_val x)]) hTau inc
  (inc @` K) f a hInj hPush.
have hPreimage : inc @^-1` (inc @` K)=K.
  apply/seteqP; split.
  - move=> x [y hy hSame]; by rewrite -(hInj _ _ hSame).
  - by move=> x hx; exists x.
rewrite hPreimage in hImage.
exact: iff_trans (iff_sym hRestricted) hImage.
Qed.
End TraceIntegrals.
