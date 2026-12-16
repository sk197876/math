(** Kolasiński, Lemma 9.19, equation (THXg-v).
    Integrate the good-fibre identity. The homogeneous comparison
    gives the negative of its omitted flux on the good base.
    Recover the two numerical sums of the sheet integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral RestrictedIntegralIdentity MeasureAlmostUP MeasureAlmostBasic MeasureIntegralBounds MeasureUpperIntegralNonnegative
  SummableRealFunctionUP SummableRealArithmetic RealTotalCharacteristicBounds NumericalSum NumericalSumDifference
  NumericalSumAdd NonnegativeSum ExtendedRealPartial ExtendedRealAddVariations.
From MK2 Require Import DecayFibreSignedIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreBalance.
Variables (R : realType) (X : choiceType) (J : countType) (mu : set X -> \bar R) (G : set X).
Variables (frozen flux : X -> R) (r v : J -> X -> R) (s t p n : J -> R) (a c Q P V A B : R).
Local Notation nu := (measure_restrict mu G).
Local Notation I f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation Ig f a := (is_measure_subset_integral mu G (real_total_integrand f) a%:E).
Local Notation f j x := (r j x+v j x).
Local Notation pos j x := (Num.max (f j x) 0).
Local Notation neg j x := (Num.max (-f j x) 0).
Local Notation f_total x := (Q*(frozen x+flux x)).

Theorem mk2_9_19_integrated_good_fibre_balance :
  is_measure mu -> measure_measurable mu G -> Ig frozen a -> Ig flux (-c) ->
  (forall j, I (r j) (s j) /\ I (v j) (t j) /\ I (fun x => Num.max (f j x) 0) (p j) /\
    I (fun x => Num.max (-f j x) 0) (n j)) ->
  nonnegative_sum setT (fun j => (p j)%:E) = A%:E ->
  nonnegative_sum setT (fun j => (n j)%:E) = B%:E ->
  numerical_sum setT (fun j => (s j)%:E) = Some P%:E ->
  numerical_sum setT (fun j => (t j)%:E) = Some V%:E ->
  measure_almost_everywhere nu [set x | numerical_sum setT (fun j => (f j x)%:E) = Some (f_total x)%:E] ->
  Q*a = P+V+Q*c.
Proof.
move=> measure_mu measured_G frozen_value homogeneous sheets total_p total_n sum_s sum_t pointwise.
have measure_nu := measure_restrict_is_measure measure_mu G.
have I_frozen := (@restricted_integral_zero_extension_iff R X mu measure_mu G _ _ measured_G).2 frozen_value.
have I_flux := (@restricted_integral_zero_extension_iff R X mu measure_mu G _ _ measured_G).2 homogeneous.
have total := @real_total_integral_add R X nu measure_nu _ _ _ _ I_frozen I_flux.
have I_total := @real_total_integral_scale R X nu measure_nu _ _ Q total.
have signs j x : 0 <= pos j x /\ 0 <= neg j x by split; rewrite le_max lexx orbT.
have diff j x : pos j x-neg j x = f j x.
  apply: EFin_inj; rewrite EFinB.
  by have := extended_parts_difference ((f j x)%:E); rewrite /extended_negative_part /extended_positive_part -EFinN -!EFin_max.
have point : measure_almost_everywhere nu [set x |
    numerical_sum setT (fun j => ((pos j x-neg j x)%R)%:E) = Some (f_total x)%:E].
  apply: (measure_almost_everywhere_mono measure_nu _ pointwise)=> x hx.
  have equal : (fun j => (pos j x-neg j x)%R%:E) = (fun j => (f j x)%:E).
    by apply: funext=> j; rewrite diff.
  by rewrite /mkset equal.
have integral_both := @mk2_9_19_integral_of_signed_fibre_actions R X J nu
  (fun j x => pos j x) (fun j x => neg j x) p n A B (fun x => f_total x) measure_nu signs
  (fun j => (sheets j).2.2) total_p total_n point.
have each j : s j+t j = p j-n j.
  have hi := @real_total_integral_add R X nu measure_nu _ _ _ _ (sheets j).1 (sheets j).2.1.
  have hn := @real_total_integral_subtract R X nu measure_nu _ _ _ _ (sheets j).2.2.1 (sheets j).2.2.2.
  have equal : (fun x => pos j x-neg j x) = (fun x => f j x) by apply: funext=> x; exact: diff.
  by rewrite equal in hn; exact: EFin_inj (measure_integral_unique hi hn).
have positive g u : (forall x, 0 <= g x) -> I g u -> (0 <= u%:E)%E.
  move=> g0 I_g.
  have pos_g := @real_total_nonnegative_almost R X nu measure_nu g g0.
  have h := @measure_upper_integral_nonnegative R X nu measure_nu _ pos_g.
  by rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) I_g.2.1) in h.
have sum_both : numerical_sum setT (fun j => (s j+t j)%:E) = Some (A-B)%:E.
  have e : (fun j => (s j+t j)%:E) = (fun j => ((p j)%:E-(n j)%:E)%E).
    by apply: funext=> j; rewrite each EFinB.
  rewrite e numerical_sum_difference; [|by move=> j _; exact: positive _ _ (fun x => (signs j x).1) (sheets j).2.2.1
    |by move=> j _; exact: positive _ _ (fun x => (signs j x).2) (sheets j).2.2.2
    |by rewrite total_p total_n !ltry].
  by rewrite total_p total_n /extended_subtract /extended_add /=.
have add_value : extended_add P%:E V%:E=Some (P+V)%:E by [].
have [_ additive] := @numerical_sum_add R J setT (fun j => (s j)%:E) (fun j => (t j)%:E)
  _ _ _ sum_s sum_t add_value.
have same_terms : (fun j => ((s j)%:E+(t j)%:E)%E) = (fun j => (s j+t j)%:E).
  by apply: funext=> j; rewrite EFinD.
rewrite same_terms in additive.
rewrite sum_both in additive.
have same_value : A-B = P+V by case: additive.
have result := EFin_inj (measure_integral_unique I_total integral_both).
rewrite same_value in result.
by rewrite -result; ring.
Qed.

End DecayGoodFibreBalance.
