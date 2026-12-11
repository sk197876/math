(** Federer (1969), 4.5.9, p. 488. The Lebesgue volume of the difference
    over a Borel base is the variation of the difference of the
    corresponding base top currents on that base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric CurrentSpaces CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed EuclideanLebesgueDimensions
  MeasureDensity MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralBounds MeasureSubsetIntegral MeasurableFunctionUP
  TopologicalBorel PartialZeroExtension PartialFunctionExtensionality
  SummableRealFunctionUP NormalTopSlab NormalTopCoefficient
  SubgraphCurrentHead SubgraphCurrentStatement SubgraphDifferenceFubini
  SubgraphMeasurableTopVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphDifferenceBaseMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation LebX := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation G := (@subgraph_current_region R n).
Local Notation rep := (@is_integration_representable_current R h2 n n setT hV).
Local Notation var T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n n setT hV T hT).
Local Notation res := (@subgraph_current_restriction R h2 n).
Local Notation measurable f :=
  (is_measure_measurable_function Leb (real_total_integrand f)).

(** Source for [subgraph_difference_base_mass]: the middle equality
    in the proof of Federer 4.5.9, p. 488, between fibre volume and
    the local variation |T_e-T|(B). Federer states this on compact
    sets. The Fubini proof applies on Borel sets as well. *)
Lemma subgraph_difference_base_mass (f k : Z -> R) (T K : C) :
  measurable f -> measurable k -> res T f -> res K k ->
  exists h : rep (K - T), forall B : set Z, borel_set B ->
    var (K - T) h B =
      LebX (((G f `\` G k) `|` (G k `\` G f)) `&` (p @^-1` B)).
Proof.
move=> hf hk hT hK.
have [h e] := @subgraph_top_difference_variation R h2 n k f K T
  hk hf hK hT.
exists h => B hB.
pose w := real_total_integrand (fun x : Z => `|k x - f x|).
rewrite e.
fold w.
rewrite (measure_with_density_laws Leb w B) /measure_subset_upper_integral.
have hF := @subgraph_difference_fubini R n f k B hB hf hk.
have ex : partial_function_zero_extension 0%E B w = real_total_integrand
    (fun x : Z => if pselect (B x) then `|k x - f x| else 0).
  apply: partial_function_graph_extensionality => x y.
  rewrite partial_function_zero_extension_graph /w !real_total_integrand_graph.
  case: pselect => hx; split.
  - by move=> [[_ hy]|[hn _]] //; case: hn.
  - by move=> hy; left.
  - by move=> [[hn _]|[_ ->]] //; case: hx.
  - by move=> hy; right; split.
rewrite ex.
exact: (measure_upper_integral_unique (measure_upper_integral_specification _ _)
  hF.2.1).
Qed.

End SubgraphDifferenceBaseMass.
