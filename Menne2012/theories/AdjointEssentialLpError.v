(** Menne (2012), Lemma 7.8, p. 42.
    The finite-exponent error estimate uses essential bounds on the
    Sobolev representatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP
  ExtendedRealOrderTopology PartialFunctionUP RealPower.
From Menne2012 Require Import AdjointBoundedLpError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EssentialLpError.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem menne_7_8_essential_lone_error_power (p M a : R) (g : X -> R) :
  1 < p -> 0 <= M ->
  measure_almost_everywhere mu [set x | 0 <= g x <= M] -> Int g a ->
  exists b : R, Int (fun x => real_power (g x) p) b /\
    0 <= b <= real_power M (p-1) * a.
Proof.
move=> hp hM hBound hg.
pose P (x : X) : Prop := 0 <= g x <= M.
pose f x := if pselect (P x) then g x else 0.
have hF x : 0 <= f x <= M.
  rewrite /f.
  case: (pselect (P x))=> hx; first exact: hx.
  by rewrite lexx hM.
have hEq : measure_almost_everywhere mu [set x | g x = f x].
  apply: (measure_almost_everywhere_mono hm _ hBound)=> x hx.
  change (g x = f x).
  rewrite /f; case: (pselect (P x))=> hn; first reflexivity.
  exact: False_rect _ (hn hx).
have hTransfer (F G : X -> R) b :
    measure_almost_everywhere mu [set x | F x=G x] ->
    Int F b -> Int G b.
  move=> hA hI.
  apply: (@measure_integral_almost_equal R X mu hm _ _ _ hI).
  apply: (measure_almost_everywhere_mono hm _ hA)=> x hx.
  exists (F x)%:E; by rewrite !real_total_integrand_graph hx.
have hInt := hTransfer g f a hEq hg.
have [b [hb hB]] := @menne_7_8_bounded_lone_error_power R X mu hm p M a f hp hF hInt.
exists b; split=> //.
apply: (hTransfer (fun x => real_power (f x) p) (fun x => real_power (g x) p) b _ hb).
apply: (measure_almost_everywhere_mono hm _ hEq)=> x hx.
change (real_power (f x) p = real_power (g x) p).
by rewrite -hx.
Qed.
End EssentialLpError.
