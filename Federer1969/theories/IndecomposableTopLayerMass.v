(** Federer (1969), 4.2.25(g), p. 423. The first positive
    characteristic layer splits the ordinary mass of the top
    current by the scalar absolute-value identity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal.
From Federer Require Import ExtendedRealOrderTopology
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric InnerNorm
  CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanLebesgueDimensions
  MeasureUP MeasureBasic MeasureSplit MeasurableFunctionUP
  MeasurableGraphEquivalence
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureIntegralAddition MeasureFiniteRealSumIntegral MeasureDensity
  MeasureSubsetIntegral MeasureCharacteristicIntegral
  PartialFunctionUP PartialFunctionPostcomposition PartialZeroExtensionLaws
  ExtendedRealPartial SummableRealFunctionUP
  MeasurableExtendedAbsolute DensityCharacteristicIntegral
  RealTotalCharacteristicBounds CharacteristicFunctionUP
  CharacteristicFunctionSealed NormalTopCoefficient SubgraphCurrentStatement
  SubgraphCurrentLocalSummable SubgraphMeasurableTopVariation
  SubgraphHeightSliceGeometry SubgraphHeightLevelPushforward
  IndecomposableTopLayer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.
Local Open Scope ring_scope.

Section IndecomposableTopLayerMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation Mt := (@CurrentMass.value R h2 n n setT hV).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation measurable f :=
  (is_measure_measurable_function Leb (real_total_integrand f)).
Local Notation restriction := (@subgraph_current_restriction R h2 n).
Local Notation repr := (@is_integration_representable_current R h2 n n setT hV).
Local Notation variation T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n n setT hV T hT).
Local Notation absval f := (real_total_integrand (fun x : Z => `|f x|)).

(** Source for [indecomposable_top_mass_from_variation]: the original
    mass of a represented top density is its absolute integral by
    4.1.7, p. 358, as used in Federer 4.2.25(g), p. 423. *)
Local Lemma indecomposable_top_mass_from_variation (f : Z -> R) (T : C) :
  measurable f ->
  (exists hT : repr T, variation T hT = measure_with_density Leb (absval f)) ->
  is_measure_integral Leb (absval f) (Mt T).
Proof.
move=> hf [hT e].
have hMeas := measurable_extended_absolute_value hm hf.
have hAbs : is_measure_measurable_function Leb (absval f).
  apply: (measurable_function_graph_equivalent _ hMeas)=> x a.
  rewrite real_total_integrand_graph; split.
  - move=> [b [/real_total_integrand_graph <- <-]].
    by [].
  - move=> <-; exists (f x)%:E; split; last by [].
    exact/real_total_integrand_graph.
have hPos := @real_total_nonnegative_almost R Z Leb hm
  (fun x => `|f x|) (fun x => normr_ge0 (f x)).
have hI := @measurable_density_subset_integral R Z Leb
  (measure_with_density Leb (absval f)) hm (absval f) setT
  (measure_with_density_laws Leb _) hPos hAbs (measure_measurable_whole hm).
have hMass := @current_open_ambient_variation_total R h2 n n setT hV T hT.
rewrite e in hMass.
rewrite -hMass.
apply: (measure_integral_graph_equivalent _ hI)=> x a.
exact: partial_zero_extension_whole_graph.
Qed.

(** Source for [indecomposable_top_density_mass]: the ordinary mass
    is the integral of the absolute real density in the top-dimensional
    application of Federer 4.2.25(g), p. 423. *)
Lemma indecomposable_top_density_mass (f : Z -> R) (T : C) :
  measurable f -> restriction T f -> is_measure_integral Leb (absval f) (Mt T).
Proof.
move=> hf hT.
apply: (@indecomposable_top_mass_from_variation f T hf).
exact: (@subgraph_measurable_top_variation R h2 n f T hf hT).
Qed.

Variable f : Z -> R.
Hypothesis hf : measurable f.
Local Notation B := (@subgraph_height_superlevel R n f 1).
Local Notation hB := (@subgraph_height_superlevel_measurable R n f 1 hf).
Local Notation chi := (@CharacteristicFunction.value R Z B).
Local Notation hChi := (@CharacteristicFunction.laws R Z B).
Local Notation Q := (@indecomposable_top_layer R h2 n f hf).

(** Source for [indecomposable_top_layer_measurable_action]: the
    first layer in Federer 4.2.25(g), p. 423, acts by its actual
    measurable indicator. *)
Local Lemma indecomposable_top_layer_measurable_action :
  measurable chi /\ restriction Q chi.
Proof.
split.
- exact: (@measure_characteristic_integral R Z Leb hm B chi hChi hB).1.
- exact: (@indecomposable_top_level_action R h2 n f hf 1).
Qed.

(** Source for [indecomposable_top_layer_mass]: the mass of the
    first positive characteristic layer is the Lebesgue measure
    of its superlevel set, in Federer 4.2.25(g), p. 423. *)
Lemma indecomposable_top_layer_mass : Mt Q = Leb B.
Proof.
have [hMeas hAction] := indecomposable_top_layer_measurable_action.
have hi := indecomposable_top_density_mass hMeas hAction.
have e : (fun x : Z => `|chi x|) = chi.
  apply: funext=> x; case: (pselect (B x))=> hx.
  - by rewrite (characteristic_on_set hChi hx) normr1.
  - by rewrite (characteristic_off_set hChi hx) normr0.
rewrite e in hi.
exact: (measure_integral_unique hi
  (@measure_characteristic_integral R Z Leb hm B chi hChi hB)).
Qed.

(** Source for [indecomposable_top_layer_zero_null]: if the first
    layer vanishes in Federer 4.2.25(g), p. 423, its superlevel set
    is Lebesgue-null. *)
Lemma indecomposable_top_layer_zero_null : Q = 0 -> Leb B = 0%E.
Proof.
move=> hQ.
by rewrite -indecomposable_top_layer_mass hQ current_mass_zero.
Qed.

(** Source for [indecomposable_top_layer_mass_split]: removing the
    first positive characteristic layer splits ordinary mass in
    Federer 4.2.25(g), p. 423, because on {f >= 1} the two
    summands are both nonnegative and elsewhere the layer is zero. *)
Lemma indecomposable_top_layer_mass_split (T : C) :
  restriction T f -> Mt T = (Mt Q + Mt (T - Q))%E.
Proof.
move=> hT.
have [hMeas hAction] := indecomposable_top_layer_measurable_action.
have hTotal := indecomposable_top_density_mass hf hT.
have hLayer := indecomposable_top_density_mass hMeas hAction.
have hDiff := @indecomposable_top_mass_from_variation
  (fun x => f x - chi x) (T - Q)
  (subgraph_current_difference_measurable hf hMeas)
  (@subgraph_top_difference_variation R h2 n f chi T Q hf hMeas hT hAction).
have hAdd : extended_add (Mt Q) (Mt (T - Q)) =
    Some ((Mt Q + Mt (T - Q))%E).
  by rewrite /extended_add
    (ge0_adde_def (current_mass_nonnegative Q)
      (current_mass_nonnegative (T - Q))).
have hSum := measure_integral_add hm hLayer hDiff hAdd.
have hGraph := real_total_sum_embedding_graph
  (fun x : Z => `|chi x|) (fun x : Z => `|f x - chi x|).
have hi := measure_integral_graph_equivalent hGraph hSum.
have e : (fun x : Z => `|chi x| + `|f x - chi x|) =
    (fun x : Z => `|f x|).
  apply: funext=> x; case: (pselect (B x))=> hx.
  - have hOne : 1 <= f x := hx.
    have hPos : 0 <= f x := le_trans ler01 hOne.
    have hRest : 0 <= f x - 1 by rewrite subr_ge0.
    by rewrite (characteristic_on_set hChi hx) normr1
      (ger0_norm hPos) (ger0_norm hRest) addrC subrK.
  - by rewrite (characteristic_off_set hChi hx) normr0 add0r subr0.
rewrite e in hi.
exact: measure_integral_unique hTotal hi.
Qed.
End IndecomposableTopLayerMass.
