(** Kolasiński, Lemmas 9.15 and 9.19.
    The sheets have exactly Q active indices almost everywhere
    on the good base. Their base volumes therefore sum to Q times
    its volume. This gives summable integral bounds for uniformly
    bounded integrands supported on the sheets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality PartialFunctionBasic
  FiniteMeasureBoundedNorm SummableRealFunctionUP CountingMeasure NonnegativeSum NonnegativeSumSupport
  NonnegativeSumScale ExtendedRealOrderTopology.
From MK2 Require Import DecaySheetMultiplicityIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreMass.
Variables (R : realType) (X : choiceType) (J : countType) (mu : set X -> \bar R) (G : set X) (A : J -> set X).
Variables (Q : nat) (v : R).
Local Notation nu := (measure_restrict mu G).
Local Notation count x := (@counting_measure R J [set j | A j x]).

Theorem mk2_9_19_total_good_base_sheet_mass :
  is_measure mu -> (forall j, measure_measurable mu (A j)) -> mu G=v%:E ->
  measure_almost_everywhere nu [set x | count x=Q%:R%:E] ->
  nonnegative_sum setT (fun j => mu (G `&` A j)) = (Q%:R*v)%:E.
Proof.
move=> measure_mu measured mass counts.
have measure_nu := measure_restrict_is_measure measure_mu G.
have vol : nu setT=v%:E by rewrite /measure_restrict setIT.
have i_count := @mk2_9_15_sheet_multiplicity_integral R X mu J A G measure_mu measured.
have i_const := @finite_measure_constant_integral R X nu measure_nu v Q%:R vol.
have same : measure_almost_equal nu (partial_function_total (fun x => count x))
    (partial_function_total (fun _ : X => (Q%:R:R)%:E)).
  apply: (@measure_almost_everywhere_mono R X nu measure_nu _ _ _ counts)=> x hx.
  exists (count x); by split; first by []; exact: esym hx.
exact: (measure_integral_unique (measure_integral_almost_equal measure_nu i_count same) i_const).
Qed.

Theorem mk2_9_19_sheet_integral_totals_are_finite (b : J -> R) (M : R) :
  is_measure mu -> (forall j, measure_measurable mu (A j)) -> mu G=v%:E ->
  measure_almost_everywhere nu [set x | count x=Q%:R%:E] -> 0 <= M ->
  (forall j, (0 <= (b j)%:E <= M%:E*mu (G `&` A j))%E) ->
  exists B : R, nonnegative_sum setT (fun j => (b j)%:E)=B%:E /\ B <= M*(Q%:R*v).
Proof.
move=> measure_mu measured mass counts M0 bound.
have exact_mass := mk2_9_19_total_good_base_sheet_mass measure_mu measured mass counts.
have order : (nonnegative_sum setT (fun j => (b j)%:E) <= (M*(Q%:R*v))%:E)%E.
  apply: le_trans (nonnegative_sum_mono _ :
    (nonnegative_sum setT (fun j => (b j)%:E) <= nonnegative_sum setT (fun j => (M%:E*mu (G `&` A j))%E))%E) _.
  - by move=> j _; exact: (andP (bound j)).2.
  rewrite (@nonnegative_sum_scale R J setT (fun j => mu (G `&` A j)) M M0
    (fun j _ => measure_nonnegative measure_mu (G `&` A j))).
  by rewrite exact_mass -EFinM.
have nonneg : (0 <= nonnegative_sum setT (fun j => (b j)%:E))%E := nonnegative_sum_nonnegative _ _.
have hfin : nonnegative_sum setT (fun j => (b j)%:E) \is a fin_num.
  by rewrite (ge0_fin_numE nonneg); apply: le_lt_trans order _; rewrite ltry.
exists (fine (nonnegative_sum setT (fun j => (b j)%:E))); split; first exact: esym (fineK hfin).
by rewrite -(fineK hfin) lee_fin in order.
Qed.

End DecayGoodFibreMass.
