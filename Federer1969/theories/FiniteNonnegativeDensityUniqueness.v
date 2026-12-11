(** Federer (1969), 4.1.31, p. 390,
    integer-coefficient postscript: identify two original
    nonnegative densities from their equal
    finite density measure. Reuse the
    finite ordered subset-integral uniqueness step
    of 2.9.8, p. 156. No
    Radon, sigma-finiteness or bounded-density assumption
    is needed for this inference. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableExtendedComparisons MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  MeasureDensityUP MeasureDensity NonnegativeSubsetIntegralComparison
  FiniteSubsetIntegralEquality SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [nonnegative_real_subset_density_integral]:
    the original nonnegative density measure
    equals its actual measurable subset
    integral, by 2.4.10, p. 85,
    supporting the density identification in
    4.1.31, p. 390. Infinite values
    are retained at this intermediate step. *)
Local Lemma nonnegative_real_subset_density_integral
    (R : realType) (X : choiceType) (mu : set X->\bar R)
    (hMu : is_measure mu) (f : X->R) (A : set X) :
  (forall x,(0<=f x)%R) ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  measure_measurable mu A ->
  is_measure_subset_integral mu A (real_total_integrand f)
    (measure_with_density mu (real_total_integrand f) A).
Proof.
move=> hNonnegative hF hA.
pose F := real_total_integrand f.
pose u x : extended_real_line R := (f x)%:E.
have hGraph x z : partial_function_graph F x z <->
    partial_function_graph (partial_function_total u) x z.
  change (partial_function_graph (real_total_integrand f) x z <-> (f x)%:E=z).
  exact: real_total_integrand_graph.
have hU : is_measure_measurable_function mu (partial_function_total u).
  exact: measurable_function_graph_equivalent hGraph hF.
have hPositive x : 0<=u x by rewrite /u lee_fin; exact: hNonnegative x.
have [a [hIntegral _]] := @nonnegative_total_subset_integral_exists R X mu hMu A u
  hA hU hPositive.
have hOriginal : is_measure_subset_integral mu A F a.
  apply: (measure_integral_graph_equivalent _ hIntegral)=> x z.
  by rewrite !partial_function_zero_extension_graph -hGraph.
have hValue : measure_with_density mu F A=a.
  rewrite (measure_with_density_laws mu F A).
  exact: measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hOriginal.2.1.
by rewrite hValue.
Qed.

(** Source for [finite_density_ordered_subset_equal]:
    equal original finite density measures
    identify the densities almost everywhere
    on any measurable set where
    they are ordered. This is
    the existing finite ordered-integral uniqueness
    argument of 2.9.8, p. 156,
    supporting 4.1.31, p. 390. *)
Local Lemma finite_density_ordered_subset_equal
    (R : realType) (X : choiceType) (mu : set X->\bar R)
    (hMu : is_measure mu) (f g : X->R) (A : set X) :
  (forall x,(0<=f x)%R) -> (forall x,(0<=g x)%R) ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  is_measure_measurable_function mu (real_total_integrand g) ->
  measure_with_density mu (real_total_integrand f) setT< +oo ->
  measure_with_density mu (real_total_integrand f)=
    measure_with_density mu (real_total_integrand g) ->
  measure_measurable mu A ->
  (forall x,A x->partial_extended_le_locus (real_total_integrand f)
    (real_total_integrand g) x) ->
  measure_almost_everywhere_on mu A
    (partial_function_agreement (real_total_integrand f) (real_total_integrand g)).
Proof.
move=> hFPositive hGPositive hF hG hFinite hEqual hA hOrder.
pose F := real_total_integrand f.
pose G := real_total_integrand g.
pose nu := measure_with_density mu F.
have hAlmostPositive : measure_almost_everywhere mu (partial_extended_nonnegative_locus F).
  apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
  exists (f x)%:E; split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin; exact: hFPositive x.
have hNu : is_measure nu := measure_with_density_is_measure hMu hAlmostPositive.
have hIF := @nonnegative_real_subset_density_integral R X mu hMu f A hFPositive hF hA.
have hIG := @nonnegative_real_subset_density_integral R X mu hMu g A hGPositive hG hA.
rewrite -hEqual in hIG.
have hSubsetFinite : nu A< +oo.
  exact: (le_lt_trans (@measure_mono R X nu hNu A setT
    (fun x (_:A x)=>Logic.I)) hFinite).
have hFiniteValue : nu A \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hNu A)).
change (is_measure_subset_integral mu A F (nu A)) in hIF.
change (is_measure_subset_integral mu A G (nu A)) in hIG.
rewrite -(fineK hFiniteValue) in hIF hIG.
exact: (@equal_finite_subset_integrals_ordered R X mu F G A (fine (nu A))
  hMu hIF hIG hOrder).
Qed.

(** Source for [finite_nonnegative_density_almost_unique]:
    equal finite nonnegative density measures
    have the same original density
    almost everywhere, supporting the integer
    postscript in 4.1.31, p. 390,
    by 2.9.8, p. 156.
    Measurable comparison sets and their
    two finite ordered integrals suffice;
    no Radon, sigma-finiteness or uniform
    bound is added. Empty carriers
    and identically zero densities remain included. *)
Theorem finite_nonnegative_density_almost_unique
    (R : realType) (X : choiceType) (mu : set X->\bar R)
    (hMu : is_measure mu) (f g : X->R) :
  (forall x,(0<=f x)%R) -> (forall x,(0<=g x)%R) ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  is_measure_measurable_function mu (real_total_integrand g) ->
  measure_with_density mu (real_total_integrand f) setT< +oo ->
  measure_with_density mu (real_total_integrand f)=
    measure_with_density mu (real_total_integrand g) ->
  measure_almost_everywhere mu [set x | f x=g x].
Proof.
move=> hFPositive hGPositive hF hG hFinite hEqual.
pose F := real_total_integrand f.
pose G := real_total_integrand g.
pose A := partial_extended_le_locus F G.
pose B := partial_extended_le_locus G F.
have hAMeas : measure_measurable mu A := measurable_extended_weak_comparison hMu hF hG.
have hBMeas : measure_measurable mu B := measurable_extended_weak_comparison hMu hG hF.
have hA := @finite_density_ordered_subset_equal R X mu hMu f g A
  hFPositive hGPositive hF hG hFinite hEqual hAMeas (fun _ hx=>hx).
have hReverseFinite : measure_with_density mu G setT< +oo by rewrite -hEqual.
have hB := @finite_density_ordered_subset_equal R X mu hMu g f B
  hGPositive hFPositive hG hF hReverseFinite (esym hEqual) hBMeas (fun _ hx=>hx).
have hAEverywhere := (measure_almost_everywhere_on_implication mu A
  (partial_function_agreement F G)).1 hA.
have hBEverywhere := (measure_almost_everywhere_on_implication mu B
  (partial_function_agreement G F)).1 hB.
have hCommon := measure_almost_everywhere_and hMu hAEverywhere hBEverywhere.
apply: (measure_almost_everywhere_mono hMu _ hCommon)=> x [hAAt hBAt].
case: (leP (f x) (g x))=> hOrder.
- have hAx : A x.
    exists (f x)%:E,(g x)%:E; split; first by apply/real_total_integrand_graph.
    split; first by apply/real_total_integrand_graph.
    by rewrite lee_fin.
  have [a [ha hb]] := hAAt hAx.
  have hFa := (real_total_integrand_graph f x a).1 ha.
  have hGa := (real_total_integrand_graph g x a).1 hb.
  exact: EFin_inj (eq_trans hFa (esym hGa)).
- have hBx : B x.
    exists (g x)%:E,(f x)%:E; split; first by apply/real_total_integrand_graph.
    split; first by apply/real_total_integrand_graph.
    rewrite lee_fin; exact: ltW hOrder.
  have [a [ha hb]] := hBAt hBx.
  have hGa := (real_total_integrand_graph g x a).1 ha.
  have hFa := (real_total_integrand_graph f x a).1 hb.
  exact: EFin_inj (eq_trans hFa (esym hGa)).
Qed.
