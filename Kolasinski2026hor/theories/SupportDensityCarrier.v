(** Kolasiński, Lemma 10.7 and Corollary 10.14. The points of
    positive integer density form a Borel carrier of the weight
    inside the open set, by Allard 3.5(1)(c). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureSupport MeasureAlmostUP MeasureAlmostBasic MetricDensities PartialFunctionUP
  PositiveMetricDensityCarrier RadonMeasureUP RadonBorelRegularity FiniteEuclideanDerivationContext
  MeasureDerivationContext TopologicalBorel BorelFamilyBasic BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures AllardRectifiableSeries
  AllardCompactnessStatement AllardLocalVarifolds AllardLocalIntegralCut AllardLocalIntegralDensity AllardLocalVarifoldRestriction
  AllardLocalVarifoldOpenRestriction AllardLocalWeightRegularity.
From Menne2012 Require Import NaturalDensityStrata.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SupportDensityCarrier.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation integer_density nu x := (exists q : nat, (0 < q)%N /\
  partial_function_graph (metric_density m nu) x (q%:R)%:E).

Definition mk2_support_density_carrier : set X :=
  (measure_support mu `&` U) `&` [set x | integer_density mu x].

Theorem mk2_10_7_integral_density_carrier :
  open U -> is_local_integral_varifold V -> borel_set mk2_support_density_carrier /\
  mu (U `\` mk2_support_density_carrier) = 0%E.
Proof.
move=> open_U integral_V.
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have [K [O [compact_K open_O _ exhaust]]] := @open_set_compact_exhaustion R n U open_U.
pose W j := @allard_local_base_cut R n m U V (K j).
pose nu j := varifold_weight (W j).
have integer_local j x : O j x -> (integer_density mu x <-> integer_density (nu j) x).
  move=> Ox.
  have agree E : E `<=` O j -> mu E = nu j E.
    by move=> sub_E; symmetry; exact: local_varifold_weight_base_cut (subset_trans sub_E (open_O j).2).
  split=> -[q [q0 density]]; exists q; split=> //.
  - exact: ((@allard_density_local_agreement R X m mu (nu j) (O j) x (open_O j).1 Ox agree _).1 density).
  exact: ((@allard_density_local_agreement R X m mu (nu j) (O j) x (open_O j).1 Ox agree _).2 density).
have each_borel j : borel_set [set x | integer_density (nu j) x].
  have integral_W : is_integral_varifold (W j) := allard_local_integral_cut open_U (compact_K j).1 (compact_K j).2 integral_V.
  have [measure_nu radon_nu] := allard_3_1 (integral_varifold_rectifiable integral_W).1.
  have finite_nu : (nu j setT < +oo)%E.
    rewrite /nu /W allard_local_base_cut_weight setTI.
    by have h := radon_compact_finite radon_nu (compact_K j).1; rewrite /W allard_local_base_cut_weight setIid in h.
  have derivation := derivation_context_measure (finite_euclidean_centered_derivation_context measure_nu
    (radon_borel_regular measure_nu radon_nu) finite_nu).
  have strata : [set x | integer_density (nu j) x] =
      \bigcup_(q in [set q : nat | (0 < q)%N]) [set x | partial_function_graph (metric_density m (nu j)) x (q%:R)%:E].
    apply/seteqP; split=> [x [q [q0 density]]|x [q q0 density]]; exists q=> //; by split.
  rewrite strata.
  apply: borel_set_countable_union (countableP _) _=> q _.
  exact: (@menne_natural_density_stratum_borel R X (nu j) m derivation q).
have on_U : U `&` [set x | integer_density mu x] = \bigcup_j (O j `&` [set x | integer_density (nu j) x]).
  apply/seteqP; split=> x.
  - move=> [Ux integer_x]; have [j _ Ox] := exhaust x Ux.
    by exists j=> //; split; last exact: (integer_local j x Ox).1 integer_x.
  move=> [j _ [Ox integer_x]]; split.
  - exact: (compact_K j).2 x ((open_O j).2 x Ox).
  exact: (integer_local j x Ox).2 integer_x.
split.
- have borel_support : @borel_set X (measure_support mu) :=
    @closed_borel_set X _ (@measure_support_closed R X mu).
  have borel_pieces : @borel_set X (\bigcup_j (O j `&` [set x | integer_density (nu j) x])).
    apply: borel_set_countable_union (countableP _) _=> j _.
    exact: (borel_family_binary_intersection (borel_sets_family X) (open_borel_set (open_O j).1) (each_borel j)).
  rewrite /mk2_support_density_carrier -setIA on_U.
  exact: (borel_family_binary_intersection (borel_sets_family X) borel_support borel_pieces).
have ae_integer := allard_local_3_5_1_c open_U integral_V.
apply: (measure_null_subset measure_mu _ ae_integer)=> x [Ux outside] integer_x.
apply: outside; split; last exact integer_x.
split; last exact Ux.
rewrite measure_support_formula=> -[G [open_G null_G] Gx].
have [q [q0 q_value]] := integer_x.
have positive : positive_metric_density_carrier m mu x.
  by exists (q%:R)%:E; split=> //; rewrite lte_fin ltr0n.
exact: (@positive_metric_density_carrier_closed_support R X m mu (~` G) measure_mu
  (open_closedC open_G) (ltac:(by rewrite /measure_almost_everywhere setCK)) x positive Gx).
Qed.

End SupportDensityCarrier.
