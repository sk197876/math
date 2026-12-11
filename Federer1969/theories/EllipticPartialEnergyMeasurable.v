(** Federer (1969), 5.2.3, p. 534: the energy integrand
    of the two measurable fields is measurable on their
    common domain. Use the same finite matrix expansion as
    in the coordinate equation on p. 537. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner EuclideanRankOneOperatorPairing
  CoordinateProjection InnerCoordinateContinuity OrthonormalFamilies InnerMetric InnerProductUP InnerSpaceCountableBase HomSpaceNormTopology
  TopologicalProductMaps CountableOpenBaseUP ProductCountableBaseConstruction
  EuclideanLebesgueHaar BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  MeasureUP MeasurableFunctionUP MeasurablePostcomposition MeasurableGraphEquivalence
  MeasureStepIntegralIdentification
  PartialFunctionUP PartialFunctionPair PartialFunctionBasic
  CountableBaseMeasurablePair RealMetricBackground SymmetricForms
  EllipticPartialEnergy EllipticSystemForms EllipticCoordinateEnergy EllipticFrozenProductMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PartialEnergyMeasurable.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hQ := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation W := (inner_metric_space hQ).
Local Notation M := (real_line_metric R).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation E := (fun i : I => euclidean_rank_one_hom (ex i.1) (ey i.2)).
Local Notation W2 := [the topologicalType of (W*W)%type].
Local Notation P := [the topologicalType of (T*W2)%type].
Variable A : X -> S_m H R^o 2.
Hypothesis hA : forall u v, is_borel_function
  (fun x : T => (elliptic_form_value (A x) u v : M)).

(** Source for [elliptic_coefficient_evaluation_borel]:
    the scalar energy in Federer 5.2.3, p. 534, evaluated
    jointly at its point and two linear-map arguments. *)
Lemma elliptic_coefficient_evaluation_borel :
  is_borel_function (fun p : P => (elliptic_form_value (A p.1) p.2.1 p.2.2 : M)).
Proof.
pose c (u : H) (i : I) := u (ex i.1) i.2.
have hC i : continuous (fun u : W => (c u i : M)) :=
  @elliptic_hom_entry_continuous R m k i.1 i.2.
have hLeft i : is_borel_function (fun p : P => (c p.2.1 i : M)).
  apply: continuous_borel_function=> p.
  exact: continuous_comp (@second_projection_continuous T W2 p)
    (continuous_comp (@first_projection_continuous W W p.2) (hC i p.2.1)).
have hRight i : is_borel_function (fun p : P => (c p.2.2 i : M)).
  apply: continuous_borel_function=> p.
  exact: continuous_comp (@second_projection_continuous T W2 p)
    (continuous_comp (@second_projection_continuous W W p.2) (hC i p.2.2)).
have hCoeff i j : is_borel_function (fun p : P => (elliptic_form_value (A p.1) (E i) (E j) : M)).
  exact: borel_function_composition (continuous_borel_function (@first_projection_continuous T W2))
    (hA (E i) (E j)).
have hE : (fun p : P => (elliptic_form_value (A p.1) p.2.1 p.2.2 : M)) =
    (fun p : P => (\sum_(i : I) \sum_(j : I)
      c p.2.1 i * c p.2.2 j * elliptic_form_value (A p.1) (E i) (E j) : M)).
  by apply: funext=> p; rewrite elliptic_coordinate_energy.
rewrite hE; apply: elliptic_borel_finite_scalar_sum=> i.
apply: elliptic_borel_finite_scalar_sum=> j.
exact: borel_finite_real_product (borel_finite_real_product (hLeft i) (hRight j)) (hCoeff i j).
Qed.

(** Source for [elliptic_partial_energy_measurable]: the
    energy defining B in Federer 5.2.3, p. 534, is formed
    on the common domain of the measurable fields. *)
Theorem elliptic_partial_energy_measurable (mu : set T -> \bar R)
    (hm : is_measure mu) (f g : partial_function T W) :
  is_measure_measurable_function mu (partial_function_total (fun x : T => x)) ->
  is_measure_measurable_function mu f -> is_measure_measurable_function mu g ->
  is_measure_measurable_function mu (elliptic_partial_energy_integrand A f g).
Proof.
move=> hId hf hg.
have [B hB] := euclidean_countable_open_base R m.
have [q [b hb]] := @hom_space_finite_basis R X Y m ex (@coordinate_basisP R m)
  k ey (@coordinate_basisP R k).
have [C hC] := @inner_space_countable_open_base R H Q hQ q b hb.
have [D hD] := @product_countable_open_base_exists W W C C hC hC.
have hPair := @countable_base_measurable_pair R T W W mu f g C C hm hC hC hf hg.
have hTriple := @countable_base_measurable_pair R T T W2 mu _ _ B D hm hB hD hId hPair.
pose ev (p : P) := (elliptic_form_value (A p.1) p.2.1 p.2.2 : M).
have hField := @measurable_function_borel_postcomposition R T P M mu hm _ ev hTriple
  elliptic_coefficient_evaluation_borel.
have hExt := measurable_partial_real_embedding hm hField.
apply: (measurable_function_graph_equivalent _ hExt)=> x z.
rewrite elliptic_partial_energy_integrand_graph.
split.
- move=> [a [[[y [u v]] [[hy [hu hv]] he]] hz]].
  change (x=y) in hy.
  subst y; exists u,v; split=> //; split=> //.
  exact: (eq_trans (congr1 (@EFin R) he) hz).
move=> [u [v [hu [hv hz]]]].
exists (elliptic_form_value (A x) u v : M); split; last exact: hz.
exists (x,(u,v)); split; last by [].
by split; last split.
Qed.
End PartialEnergyMeasurable.
