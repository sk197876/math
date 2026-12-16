(** Kolasiński, Lemma 9.19, equation (THXg-v).
    The positive and negative contributions of the signed sheet
    integrand have finite total integrals. The uniform bound is
    charged only on each sheet's own base. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureIntegralUniqueness MeasureSubsetIntegral MeasureSubsetConstantIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP SummableTotalVariations RealTotalCharacteristicBounds
  PartialFunctionBasic PartialZeroExtension ExtendedRealPartial MeasureAlmostUP NonnegativeSum CountingMeasure MeasureNonnegativeIntegral.
From MK2 Require Import DecayGoodFibreMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreVariations.
Variables (R : realType) (X : choiceType) (J : countType) (mu : set X -> \bar R) (G : set X) (A : J -> set X).
Variables (f : J -> X -> R) (a : J -> R) (Q : nat) (v M : R).
Local Notation nu := (measure_restrict mu G).
Local Notation count x := (@counting_measure R J [set j | A j x]).
Local Notation I g a := (is_measure_integral nu (real_total_integrand g) a%:E).
Local Notation pos j x := (Num.max (f j x) 0).
Local Notation neg j x := (Num.max (-f j x) 0).

Theorem mk2_9_19_good_base_sheet_variations :
  is_measure mu -> (forall j, measure_measurable mu (A j)) -> mu G=v%:E ->
  measure_almost_everywhere nu [set x | count x=Q%:R%:E] -> 0 <= M ->
  (forall j x, A j x -> `|f j x| <= M) -> (forall j x, ~ A j x -> f j x=0) ->
  (forall j, I (f j) (a j)) ->
  exists (p n : J -> R) (P N : R),
    (forall j, I (fun x => pos j x) (p j) /\ I (fun x => neg j x) (n j)) /\
    nonnegative_sum setT (fun j => (p j)%:E) = P%:E /\ nonnegative_sum setT (fun j => (n j)%:E) = N%:E.
Proof.
move=> measure_mu measured mass counts M0 bounded zero I_f.
have measure_nu := measure_restrict_is_measure measure_mu G.
have variations j : exists p n, I (fun x => pos j x) p /\ I (fun x => neg j x) n.
  have real_fn : is_measure_integral nu (partial_function_total (fun x => ((f j x)%:E : extended_real_line R))) (a j)%:E.
    by apply: (measure_integral_graph_equivalent _ (I_f j))=> x z; rewrite real_total_integrand_graph.
  have [p [n [hp hn]]] := @summable_total_variations R X nu measure_nu (fun x => (f j x)%:E) (ex_intro _ (a j) real_fn).
  exists p,n; split.
  - by apply: (measure_integral_graph_equivalent _ hp)=> x z;
      rewrite real_total_integrand_graph /partial_function_total /= /extended_positive_part -EFin_max.
  by apply: (measure_integral_graph_equivalent _ hn)=> x z;
    rewrite real_total_integrand_graph /partial_function_total /= /extended_negative_part /extended_positive_part -EFinN -EFin_max.
have both j : exists y : R*R, I (fun x => pos j x) y.1 /\ I (fun x => neg j x) y.2.
  have [p [n [hp hn]]] := variations j.
  by exists (p,n).
have [values value] := choice both.
have integral_bound j (g : X -> R) b :
    (forall x, 0 <= g x) -> (forall x, A j x -> g x <= M) -> (forall x, ~ A j x -> g x=0) -> I g b ->
    (0 <= b%:E <= M%:E*mu (G `&` A j))%E.
  move=> g0 bound_g zero_g Ig.
  have nonneg := @real_total_nonnegative_almost R X nu measure_nu g g0.
  have positive := @nonnegative_measurable_function_integral R X nu measure_nu _ Ig.1 nonneg.
  apply/andP; split.
  - by have := positive.2; rewrite (measure_integral_unique positive.1 Ig).
  pose K x := if pselect (A j x) then M else 0.
  have hr_on x : A j x -> K x=M by move=> hx; rewrite /K; case: (pselect (A j x)).
  have hr_off x : ~ A j x -> K x=0 by move=> hx; rewrite /K; case: (pselect (A j x)).
  have subset := @measure_nonnegative_constant_subset_integral R X nu (A j) M%:E measure_nu
    (measure_restrict_measurable G (measured j)) (ltac:(by rewrite lee_fin)).
  have real_subset : is_measure_subset_integral nu (A j) (real_total_integrand (fun _ => M)) (M%:E*nu (A j))%E.
    apply: (measure_integral_graph_equivalent _ subset)=> x z.
    case: (pselect (A j x))=> Ax.
    - by rewrite !(partial_function_zero_extension_on _ _ _ Ax) real_total_integrand_graph.
    by rewrite !(partial_function_zero_extension_off _ _ _ Ax).
  have bound_integral := (@real_subset_integral_total R X nu (A j) (fun _ => M) K _ hr_on hr_off).1 real_subset.
  have point x : g x <= K x.
    by rewrite /K; case: (pselect (A j x))=> h; [exact: bound_g | rewrite zero_g].
  exact: (@measure_integral_monotone R X nu measure_nu _ _ _ _ Ig bound_integral
    (@real_total_pointwise_order_almost R X nu measure_nu _ _ point)).
have hp j : (0 <= (values j).1%:E <= M%:E*mu (G `&` A j))%E.
  apply: (@integral_bound j (fun x => pos j x) _ _ _ _ (value j).1).
  - by move=> x; rewrite le_max lexx orbT.
  - by move=> x Ax; rewrite ge_max M0 andbT; exact: le_trans (ler_norm _) (bounded j x Ax).
  by move=> x off; rewrite (zero j x off) maxxx.
have hn j : (0 <= (values j).2%:E <= M%:E*mu (G `&` A j))%E.
  apply: (@integral_bound j (fun x => neg j x) _ _ _ _ (value j).2).
  - by move=> x; rewrite le_max lexx orbT.
  - move=> x Ax; rewrite ge_max M0 andbT.
    have lower := ler_norm (-f j x).
    rewrite normrN in lower.
    exact: le_trans lower (bounded j x Ax).
  by move=> x off; rewrite (zero j x off) oppr0 maxxx.
have [P [sum_p _]] := @mk2_9_19_sheet_integral_totals_are_finite R X J mu G A Q v (fun j => (values j).1) M
  measure_mu measured mass counts M0 hp.
have [N [sum_n _]] := @mk2_9_19_sheet_integral_totals_are_finite R X J mu G A Q v (fun j => (values j).2) M
  measure_mu measured mass counts M0 hn.
by exists (fun j => (values j).1),(fun j => (values j).2),P,N.
Qed.

End DecayGoodFibreVariations.
