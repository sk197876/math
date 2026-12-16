(** Menne (2012), Lemma 5.5, p. 27, for the natural multiplicity
    weights used in the good fibres of Lemma 5.7. Count each natural
    weight by its unit layers, apply Federer 2.10.10 to each layer
    and sum the resulting nonnegative measurable functions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  ExtendedRealOrderTopology SummableRealFunctionUP MeasureIntegralGraphEquivalence
  CharacteristicFunctionUP MeasureCharacteristicIntegral
  TotalCountableNonnegativeIntegral CompleteMetricUP TopologicalBorel
  MappingMultiplicity CountingMeasure BorelMultiplicityIntegral
  BorelImageCoverCost BorelCaratheodoryMeasure
  NonnegativeSum NonnegativeSumSupport NonnegativeSumProduct NonnegativeSumRestriction
  FiniteCoverMeasureBounds.
From Menne2012 Require Import UniversalMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section NaturalFibreMultiplicity.
Variables (R : realType) (X : choiceType) (Y : Type).
Variables (f : X -> Y) (B : set X) (g : X -> nat).
Local Notation Layer j := (B `&` [set x | (j < g x)%N]).

Definition menne_natural_fibre_sum (y : Y) : extended_real_line R :=
  nonnegative_sum (mapping_fibre f B y) (fun x => (g x)%:R%:E).

Local Lemma natural_weight_as_layers (k : nat) :
  nonnegative_sum setT (fun j : nat => if (j < k)%N then 1 else 0)
    = (k%:R : R)%:E.
Proof.
have levels : [set j : nat | (j < k)%N] = val @` [set: 'I_k].
  apply/seteqP; split=> j.
  - move=> hj; by exists (Ordinal hj).
  - by move=> [i _ <-]; exact: ltn_ord.
have e : (fun j : nat => if (j < k)%N then 1 else 0)
    = (fun j => if j \in [set j | (j < k)%N] then 1 else (0 : \bar R)).
  apply: funext=> j.
  have test : (j \in [set j | (j < k)%N]) = (j < k)%N.
    by apply/idP/idP; rewrite in_setE.
  by rewrite test.
rewrite e nonnegative_sum_restrict setTI levels.
rewrite nonnegative_sum_injective_image; last first.
- by move=> i _; rewrite lee_fin ler01.
- by move=> i j _ _; exact: val_inj.
rewrite finite_type_nonnegative_sum; last by move=> i; rewrite lee_fin ler01.
change (\sum_(i : 'I_k) (1 : R)%:E = k%:R%:E).
by rewrite sumEFin sumr_const card_ord.
Qed.

Lemma menne_natural_fibre_sumE y :
  menne_natural_fibre_sum y =
    nonnegative_sum setT (fun j => @mapping_multiplicity R _ _ f (Layer j) y).
Proof.
pose E := mapping_fibre f B y.
pose c (p : X * nat) : \bar R := if (p.2 < g p.1)%N then 1 else 0.
have c_nonnegative p : (E `*` setT) p -> 0 <= c p.
  by move=> _; rewrite /c; case: ifP=> _; rewrite ?lee_fin ?ler01.
have e1 : nonnegative_sum (E `*` setT) c = menne_natural_fibre_sum y.
  rewrite nonnegative_sum_product_first //.
  apply: nonnegative_sum_ext=> x _.
  by rewrite /c /menne_natural_fibre_sum /= natural_weight_as_layers.
rewrite -e1 nonnegative_sum_product_second //.
apply: nonnegative_sum_ext=> j _.
have e : E `&` [set x | (j < g x)%N] = mapping_fibre f (Layer j) y.
  apply/seteqP; split=> x.
  - by move=> [[hx hfx] hg]; split=> //; split.
  - by move=> [[hx hg] hfx]; split=> //; split.
rewrite /mapping_multiplicity counting_measure_sum -e -nonnegative_sum_restrict.
apply: nonnegative_sum_ext=> x _.
have test : (x \in [set x | (j < g x)%N]) = (j < g x)%N.
  by apply/idP/idP; rewrite in_setE.
by rewrite /c /= test.
Qed.

(** The fibre integral with respect to counting measure in
    Federer 3.2.22(3), as used in the proof of Menne 5.7(7). *)
Theorem menne_natural_fibre_counting_integral y :
  is_measure_integral (@counting_measure R X)
    (real_total_integrand (fun x => if `[< mapping_fibre f B y x >] then (g x)%:R else 0%R))
    (menne_natural_fibre_sum y).
Proof.
pose fibre j := mapping_fibre f (Layer j) y.
pose s j (x : X) : R := if `[< fibre j x >] then 1%R else 0%R.
pose u j (x : X) : extended_real_line R := (s j x)%:E.
have nonnegative j x : 0 <= u j x.
  by rewrite /u /s; case: ifP=> _; rewrite lee_fin ?ler01.
have integral j : is_measure_integral (@counting_measure R X)
    (partial_function_total (u j)) (@mapping_multiplicity R _ _ f (Layer j) y).
  have characteristic : is_characteristic_function (fibre j) (s j).
    split=> x hx.
    - by rewrite /s (asboolT hx).
    - by rewrite /s (asboolF hx).
  have integral := @measure_characteristic_integral R X (@counting_measure R X)
    (counting_measure_is_measure R X) (fibre j) (s j) characteristic
    (@counting_measure_measurable R X (fibre j)).
  change (is_measure_integral (@counting_measure R X) (real_total_integrand (s j))
    (@mapping_multiplicity R _ _ f (Layer j) y)) in integral.
  apply: (measure_integral_graph_equivalent _ integral)=> x a.
  by rewrite real_total_integrand_graph /u.
have summed := @total_countable_nonnegative_integral R X nat (@counting_measure R X)
  (counting_measure_is_measure R X) setT u _ (countableP _) (fun j _ => nonnegative j)
  (fun j _ => integral j).
rewrite menne_natural_fibre_sumE.
apply: (measure_integral_graph_equivalent _ summed)=> x a.
rewrite real_total_integrand_graph.
have value : nonnegative_sum setT (fun j => u j x) =
    (if `[< mapping_fibre f B y x >] then (g x)%:R else 0%R)%:E.
  case: (asboolP (mapping_fibre f B y x))=> hx.
  - rewrite -natural_weight_as_layers.
    apply: nonnegative_sum_ext=> j _.
    have fibre_layer : fibre j x <-> (j < g x)%N.
      by have [hxB hxF] := hx; split; [move=> [[]]|move=> hj; split; first split].
    rewrite /u /s; case: asboolP=> hj.
    + by rewrite (fibre_layer.1 hj).
    + have hfalse : (j < g x)%N = false by apply/negP=> h; exact: hj (fibre_layer.2 h).
      by rewrite hfalse.
  - change (nonnegative_sum setT (fun j => u j x) = 0%E).
    apply: nonnegative_sum_zero=> j _.
    rewrite /u /s; case: asboolP=> //.
    by move=> [[hxB _] hxF]; exfalso; exact: hx (conj hxB hxF).
change (nonnegative_sum setT (fun j => u j x) = a <->
  (if `[< mapping_fibre f B y x >] then (g x)%:R else 0%R)%:E = a).
by rewrite value.
Qed.

End NaturalFibreMultiplicity.

Theorem menne_5_5_natural (R : realType) (X : metricType R)
    (Y : topologicalType) (f : X -> Y) (B : set X) (g : X -> nat) :
  is_complete_metric_space X ->
  (exists D : set X, countable D /\ dense D) ->
  hausdorff_space Y -> continuous f ->
  (forall j, borel_set (B `&` [set x | (j < g x)%N])) ->
  menne_universally_measurable_function R (@menne_natural_fibre_sum R _ _ f B g).
Proof.
move=> complete_X sep_X hausdorff_Y hf borel_layer U hU mu hm hclosed.
have [D [count_D dense_D]] := sep_X.
pose layers j := B `&` [set x | (j < g x)%N].
pose u j (y : Y) : extended_real_line R :=
  @mapping_multiplicity R _ _ f (layers j) y.
pose a j := borel_caratheodory_measure (borel_image_cover_cost f mu) (layers j).
have integral_layer j : is_measure_integral mu (partial_function_total (u j)) (a j).
  apply: (@borel_multiplicity_integral R X Y f mu hm D (layers j)
    count_D dense_D _ (borel_layer j)).
  by move=> A hA; exact: (@menne_5_2_4 R X Y f A
    complete_X sep_X hausdorff_Y hf hA mu hm hclosed).
have integral := @total_countable_nonnegative_integral R Y nat mu hm
  setT u a (countableP _) (fun j _ => @mapping_multiplicity_nonnegative R _ _ f (layers j))
  (fun j _ => integral_layer j).
have h := measurable_function_open_preimage integral.1 hU.
rewrite partial_function_total_preimage in h.
have e : (fun y => nonnegative_sum setT (fun j => u j y)) =
    @menne_natural_fibre_sum R _ _ f B g.
  by apply: funext=> y; rewrite menne_natural_fibre_sumE.
by rewrite e in h.
Qed.
