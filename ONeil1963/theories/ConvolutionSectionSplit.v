(** O'Neil (1963), proof of Lemma 1.5.
    For ordinary convolution of nonnegative inputs, split the
    section integral at the quantile of the first factor. The
    capped and excess terms add to the original convolution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic MeasureIntegralGraphEquivalence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionSectionSplit.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (eta : set Y -> \bar R).
Variables (f : X -> R) (G : Y -> X -> R) (h l e : Y -> R) (a : R).
Local Notation c x := (Num.min a (f x)).
Local Notation b x := (Num.max 0 (`|f x| - a)).
Local Notation I y g v := (is_measure_integral mu (real_total_integrand (fun x => g x*G y x)) v%:E).

Theorem oneil_1_5_split_convolution_sections :
  is_measure mu -> is_measure eta -> (forall x, 0 <= f x) ->
  measure_almost_everywhere eta [set y | I y f (h y)] ->
  measure_almost_everywhere eta [set y | I y (fun x => c x) (l y)] ->
  measure_almost_everywhere eta [set y | I y (fun x => b x) (e y)] ->
  measure_almost_everywhere eta [set y | h y=l y+e y].
Proof.
move=> measure_mu measure_eta f0 Ih Il Ie.
apply: (@measure_almost_everywhere_mono R Y eta measure_eta _ _ _
  (measure_almost_everywhere_and measure_eta Ih (measure_almost_everywhere_and measure_eta Il Ie))).
move=> y [main [low high]].
have cut x : c x+b x=f x.
  rewrite (ger0_norm (f0 x)).
  case: (leP (f x) a)=> order.
  - have hmin : c x=f x := min_r order.
    have hmax : Num.max 0 (f x-a)=0 by rewrite max_l ?subr_le0.
    by rewrite ?hmin ?hmax addr0.
  have hmin : c x=a := min_l (ltW order).
  have hmax : Num.max 0 (f x-a)=f x-a by rewrite max_r ?subr_ge0 ?ltW.
  by rewrite ?hmin ?hmax addrC subrK.
have join := @real_total_integral_add R X mu measure_mu _ _ _ _ low high.
have same : (fun x => c x*G y x+b x*G y x)=(fun x => f x*G y x).
  by apply: funext=> x; rewrite -mulrDl cut.
rewrite same in join.
exact: EFin_inj (measure_integral_unique main join).
Qed.

End ConvolutionSectionSplit.
