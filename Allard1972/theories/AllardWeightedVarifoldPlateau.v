(** Allard (1972), 4.2 and 5.1(1), pp. 435 and 445.
    A smooth cutoff equal to one on an open set preserves
    the varifold, its weight and its variation on that set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  RealMetricBackground MeasureUP MeasureBasic MeasureDensityUP MeasureDensity MeasurePushforward
  MeasureCharacteristicRegular CharacteristicFunctionUP CharacteristicFunctionConstruction
  MeasureBoundGraphEquivalence MeasureSubsetIntegral RadonBorelRegularity BorelRegularMeasureUP
  PartialFunctionUP PartialZeroExtension SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardFirstVariationLocality AllardWeightedFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedVarifoldPlateau.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation point := (@grassmann_bundle_point R n k).
Variables (V : set GB -> \bar R) (chi : X -> R^o).
Local Notation weight := (fun z : GB => chi z.1).
Local Notation W := (measure_with_density V (real_total_integrand weight)).

Theorem allard_weighted_varifold_plateau (G : set X) :
  is_varifold V -> open G -> continuous (chi : X -> S) -> (forall x, 0 <= chi x) ->
  (forall x, G x -> chi x = 1) ->
  [ /\ (forall A, A `<=` point @^-1` G -> W A = V A),
    (forall A, A `<=` G -> varifold_weight W A = varifold_weight V A) &
    forall A, A `<=` G -> total_first_variation W A = total_first_variation V A ].
Proof.
move=> is_V open_G continuous_chi positive_chi plateau.
have is_W := allard_weighted_varifold is_V continuous_chi positive_chi.
have [measure_V radon_V] := is_V.
have measures_agree A : A `<=` point @^-1` G -> W A = V A.
  move=> A_G.
  have [indicator spec] := @characteristic_function_exists R GB A.
  have hull := @regular_measure_characteristic_upper_integral R GB V measure_V A indicator spec
    (borel_regular_is_regular measure_V (radon_borel_regular measure_V radon_V)).
  have h := (measure_with_density_laws V (real_total_integrand weight)) A.
  rewrite /measure_subset_upper_integral in h.
  rewrite h -hull.
  apply: measure_upper_integral_graph_equivalent=> z value.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
  case: (pselect (A z))=> hz.
  - have h1 := plateau _ (A_G z hz).
    rewrite (characteristic_on_set spec hz) h1.
    by split; [move=> [[_ eq]|[bad _]]; [exact: eq|exfalso; apply: bad] | move=> eq; left; split].
  - rewrite (characteristic_off_set spec hz).
    split.
    + by move=> [[bad _]|[_ ->]].
    + by move=> <-; right; split.
split; first exact: measures_agree.
- move=> A A_G; rewrite /varifold_weight /measure_pushforward.
  exact: measures_agree _ (fun z hz => A_G _ hz).
- move=> A A_G; symmetry.
  exact: (@allard_first_variation_locality R n k V W G is_V is_W open_G (fun B h => esym (measures_agree B h)) A A_G).
Qed.

End WeightedVarifoldPlateau.
