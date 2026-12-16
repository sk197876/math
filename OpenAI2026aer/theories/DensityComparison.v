(** OpenAI (2026), Lemma 2.3(4), blueprint lt:jacobian.
    The comparisons with the count N of positive integer densities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityComparison.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (mn : (m <= n)%N).

Variable Xi : E -> J.
Variable D : E -> H.
Variable curved : bool.
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable V : set L -> \bar R.
Hypotheses (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).
Variable B : set X.
Hypotheses (compactB : compact B) (bs : B `<=` S).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).


(** Source for [aer_density_comparison]: blueprint lt:jacobian,
    item:lt:jac:compare. Replace the sum over sheets by N on the
    Borel sets and in the signed comparisons. *)
Theorem aer_density_comparison :
  (forall Z : set X, borel_set Z -> Z `<=` B ->
    exists a b d t : R, [ /\ nu Z = a%:E,
      is_measure_subset_integral Ha Z (partial_function_total
        (fun y => (count y : extended_real_line R))) b%:E,
      proj e Z = d%:E, proj l Z = t%:E & `|a-b| <= K * (d+t) ]) /\
  (forall (g : X -> line) (C : R), is_borel_function g -> 0 <= C ->
    (forall y, `|g y| <= C) -> (forall y, ~ B y -> g y = 0) ->
    exists a b d t : R, [ /\ int nu g a,
      is_measure_subset_integral Ha S (real_total_integrand (fun y => g y * fine (count y))) b%:E,
      int (proj e) (fun y => `|g y|) d, int (proj l) (fun y => `|g y|) t &
      `|a-b| <= K * (d+t) ]).
Proof.
have [var [c [A [posc inside measurable rect expansion]]]] := integral.
have sheets : aer_sheets V A c by constructor.
have [sets tests] := @aer_tube_comparison R n m S U k tube high mn Xi D curved
  tensor dh flat V var proper A c sheets B compactB bs.
have same := aer_count_agreement (aer_tube_open tube) var sheets smooth.
have mh := @hausdorff_measure_is_measure R X m.
split.
- move=> Z bz zb; have [a [b [d [t [ma mb md mt bound]]]]] := sets Z bz zb.
  exists a,b,d,t; split=> //.
  apply: (measure_integral_almost_equal mh mb).
  apply: (measure_almost_everywhere_mono mh _ same)=> y eqn.
  have law := @CharacteristicFunction.laws R X Z.
  case: (pselect (Z y))=> zy.
  + exists (count y); split.
    * by rewrite /= (characteristic_on_set law zy) mul1e eqn.
    by rewrite partial_function_zero_extension_on.
  exists 0%E; split.
  + by rewrite /= (characteristic_off_set law zy) mul0e.
  by rewrite partial_function_zero_extension_off.
move=> g C bg c0 bound off.
have [a [b [d [t [ma mb md mt cmp]]]]] := tests g C bg c0 bound off.
exists a,b,d,t; split=> //.
apply: ((@real_subset_integral_total R X Ha S _ (fun y => g y * fine (count y))
  _ (fun _ _ => erefl) _).2).
by move=> y sy; rewrite (off y (fun by' => sy (@bs y by'))) mul0r.
apply: (measure_integral_almost_equal mh mb).
apply: (measure_almost_everywhere_mono mh _ same)=> y eqn.
exists (g y * fine (count y))%:E; by rewrite !real_total_integrand_graph eqn.
Qed.
(** Source for [aer_density_continuous_test]: blueprint lt:jacobian,
    item:lt:jac:compare, last display. Use the zero extension of a
    continuous test on S supported on the compact set B. *)
Theorem aer_density_continuous_test (g : X -> line) :
  {within S, continuous g} -> (forall y, ~ B y -> g y = 0) ->
  exists a b d t : R, [ /\ int nu g a,
    is_measure_subset_integral Ha S (real_total_integrand (fun y => g y * fine (count y))) b%:E,
    int (proj e) (fun y => `|g y|) d, int (proj l) (fun y => `|g y|) t &
    `|a-b| <= K * (d+t) ].
Proof.
move=> cg off.
have cb : {within B, continuous g}.
  rewrite continuousP in cg; rewrite continuousP; move=> O oo.
  have [Z oz eqn] := (open_subspaceP S _).1 (cg O oo).
  apply/open_subspaceP; exists Z=> //.
  by rewrite -{1}(setIidr bs) !setIA eqn -setIA (setIidr bs).
have [C bound] := @compact_real_bounded R (g @` B) (continuous_compact cb compactB).
have c0 : 0 <= Num.max 0 C by rewrite le_max lexx.
have high_g y : `|g y| <= Num.max 0 C.
  case: (pselect (B y))=> by'; last by rewrite (off _ by') normr0.
  by rewrite le_max (bound _ (imageP g by')) orbT.
apply: (aer_density_comparison.2 g (Num.max 0 C) _ c0 high_g off).
move=> O oo.
have bb := closed_borel_set (compact_closed (@metric_hausdorff R X) compactB).
have [Z oz eqn] := (open_subspaceP B _).1 ((continuousP _).1 cb O oo).
have pre : borel_set ((g @^-1` O) `&` B).
  rewrite -eqn; exact (borel_family_binary_intersection (borel_sets_family X)
    (open_borel_set oz) bb).
case: (pselect (O 0))=> o0.
- have same : g @^-1` O = ((g @^-1` O) `&` B) `|` (~` B).
    apply/seteqP; split=> y.
    + by move=> oy; case: (pselect (B y))=> by'; [left|right].
    by move=> [[oy _]|by'] //; rewrite /preimage /= (off _ by').
  rewrite same; exact (borel_family_binary_union (borel_sets_family X)
    pre (borel_set_complement bb)).
have sub : g @^-1` O `<=` B.
  move=> y oy; apply: contrapT=> by'; apply: o0.
  by move: oy; rewrite /preimage /= (off _ by').
by rewrite (setIidl sub) in pre.
Qed.
End DensityComparison.
