(** Giusti (2003), section 3.3, p. 89. Restriction to the
    smaller patch preserves the Lebesgue error bound obtained
    for the translated zero extensions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureLpAlmostEquality AdmissibleDeformationRectifiableRestriction PartialFunctionBasic TotalScalarLpUP TotalScalarLpAlmostEquality TotalScalarLpFiniteSeminorm.
From GT2001 Require Import MollificationLpRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMollificationRestriction.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Variable V : set X.
Hypothesis hVM : measure_measurable mu V.
Local Notation nu := (measure_restrict mu V).
Local Notation hn := (measure_restrict_is_measure hm V).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation L rho f := (total_scalar_lp rho p%:E f).
Local Notation N rho f := (finite_total_scalar_lp_norm rho p%:E f).

Lemma giusti_3_6_mollification_restriction_bound (f g : X -> R) :
  L mu f -> (forall x, V x -> f x=g x) -> L nu g /\ N nu g <= N mu f.
Proof.
move=> hf he.
have [hF hB] := @gt_7_2_restriction_lp_bound R X mu hm p hp V hVM f hf.
have hA : measure_almost_everywhere nu [set x : X | f x=g x].
  exact: (@measure_almost_everywhere_mono R X nu hn V _ he
    (@measure_restrict_almost_everywhere_set R X mu hm V)).
have hEq : measure_almost_equal nu (total_scalar_function f) (total_scalar_function g).
  apply: (@measure_almost_everywhere_mono R X nu hn _ _ _ hA)=> x hx.
  by exists (f x); split=> //; rewrite hx.
have hG := @measure_lp_function_almost_equal R X R^o NS GS nu hn p _ _
  ((@total_scalar_lp_finite_equivalence R X nu hn p f).1 hF) hEq.
have hGL := (@total_scalar_lp_finite_equivalence R X nu hn p g).2 hG.
split=> //.
rewrite /finite_total_scalar_lp_norm -(@total_scalar_lp_norm_almost_equal R X nu hn p%:E f g hF hGL hA).
exact: hB.
Qed.
End BoundaryMollificationRestriction.
