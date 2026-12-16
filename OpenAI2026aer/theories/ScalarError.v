(** OpenAI (2026), Lemma 2.5. Bound the two error integrals
    in the comparison of the projected mass with the count. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP LatticeL1ApproximationLaws
  RealTotalCharacteristicBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ErrorBound.
Variables (R : realType) (X : choiceType) (D L : set X -> \bar R).
Hypotheses (md : is_measure D) (ml : is_measure L).
Variable Z : set X.
Hypotheses (dz : measure_measurable D Z) (lz : measure_measurable L Z).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_scalar_integral_error]: blueprint eq:lt:count-area.
    Include the case in which the bound for the test is zero. *)
Lemma aer_scalar_integral_error (g : X -> R) (H d : R) :
  0 <= H -> (forall x, `|g x| <= H) -> (forall x, ~ Z x -> g x = 0) ->
  int D (fun x => `|g x|) d -> (d%:E <= D Z * H%:E)%E.
Proof.
move=> hn bound off di.
case: (ltP 0 H)=> hp.
- rewrite muleC; apply: (real_total_integral_supported_upper_bound md dz hp di).
  + by move=> x _; exact (bound x).
  by move=> x nx; rewrite (off x nx) normr0.
have hz : H = 0 by apply/eqP; rewrite eq_le hp hn.
have gz : (fun x => `|g x|) = (fun _ => 0).
  by apply: funext=> x; apply/eqP; rewrite eq_le normr_ge0 -{1}hz (bound x).
rewrite gz in di.
by rewrite (measure_integral_unique di (real_total_zero_integral md)) hz mule0.
Qed.

End ErrorBound.

Section ScalarError.
Variables (R : realType) (X : choiceType) (D L : set X -> \bar R).
Hypotheses (md : is_measure D) (ml : is_measure L).
Variable Z : set X.
Hypotheses (dz : measure_measurable D Z) (lz : measure_measurable L Z).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_scalar_error_pair]: blueprint eq:lt:count-area.
    Use the sum of the two masses on the open chart image. *)
Lemma aer_scalar_error_pair (g : X -> R) (H d t E : R) :
  (D Z + L Z <= E%:E)%E -> 0 <= H -> (forall x, `|g x| <= H) ->
  (forall x, ~ Z x -> g x = 0) ->
  int D (fun x => `|g x|) d -> int L (fun x => `|g x|) t ->
  d+t <= E*H.
Proof.
move=> mass hn bound off di ti.
have high := aer_scalar_integral_error md dz hn bound off di.
have low := @aer_scalar_integral_error R X L ml Z lz g H t hn bound off ti.
rewrite -lee_fin EFinD EFinM.
have hp : (0 <= H%:E)%E by rewrite lee_fin.
apply: (le_trans (leeD high low)).
rewrite -(@ge0_muleDl R H%:E (D Z) (L Z) (measure_nonnegative md Z) (measure_nonnegative ml Z)).
exact (lee_wpmul2r hp mass).
Qed.
End ScalarError.
