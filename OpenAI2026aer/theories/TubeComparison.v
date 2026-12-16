(** OpenAI (2026), Lemma 2.3(4), blueprint st:curved and lt:jacobian.
    Comparison of the three projected measures with the counting integral. *)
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
From OpenAI2026aer Require Import ReferenceWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeComparison.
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

(** Source for [aer_reference_data]: blueprint st:curved,
    eq:st:lambda. Fix the two fields and the choice of the formula
    before restricting the reference surface. *)
Theorem aer_reference_data :
  exists (Xi : E -> J) (D : E -> H) (curved : bool),
    [ /\ @aer_reference_tensor R n m S Xi,
      @aer_tangential_derivative R n m S (aer_mean_field Xi) D &
      (curved = false <-> forall y, S y -> forall u v, Xi y u v = 0) ].
Proof.
have surface := aer_tube_manifold tube.
have [Xi tensor] := @aer_reference_tensor_exists R n m S surface.
have ch := @aer_mean_field_class R n m S Xi surface tensor 1 high.
have [D dh] := @aer_tangential_derivative_exists R n m S (aer_mean_field Xi) surface ch.
case: (pselect (forall y, S y -> forall u v, Xi y u v = 0))=> flat.
- by exists Xi,D,false; split=> //; split.
by exists Xi,D,true; split=> //; split.
Qed.

Variable Xi : E -> J.
Variable D : E -> H.
Variable curved : bool.
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable V : set L -> \bar R.
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).
Variables (A : nat -> set X) (c : nat -> nat).
Hypothesis sheets : aer_sheets V A c.
Variable B : set X.
Hypotheses (compactB : compact B) (bs : B `<=` S).
Local Notation count := (@aer_fibre_count R X X p A c).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).

(** Source for [aer_tube_comparison]: blueprint lt:jacobian,
    item:lt:jac:compare. The two comparisons hold with the same
    representation as the area formula. The tests may be signed. *)
Theorem aer_tube_comparison :
  (forall P : set X, borel_set P -> P `<=` B ->
    exists a b d t : R, [ /\ nu P = a%:E,
      is_measure_integral Ha (partial_function_total (fun y =>
        (((@CharacteristicFunction.value R X P y)%:E * count y)%E : extended_real_line R))) b%:E,
      proj e P = d%:E, proj l P = t%:E & `|a-b| <= K * (d+t) ]) /\
  (forall (g : X -> line) (C : R), is_borel_function g -> 0 <= C ->
    (forall y, `|g y| <= C) -> (forall y, ~ B y -> g y = 0) ->
    exists a b d t : R, [ /\ int nu g a, int Ha (fun y => g y * fine (count y)) b,
      int (proj e) (fun y => `|g y|) d, int (proj l) (fun y => `|g y|) t &
      `|a-b| <= K * (d+t) ]).
Proof.
have [P smooth] := (@norm_class_firstP R E E N N GN GN U p).1 (aer_nearest_class_one tube).1.
have op := aer_tube_open tube.
have M0 : 0 < M by rewrite exprn_gt0.
have bound z := (andP (@aer_nearest_weight_bound R n m U S k mn tube P smooth z)).2.
have maps := @aer_tube_range R n m S U k tube.
have e0 := @aer_tube_tilt_nonnegative R n m S U k tube.
have ce := @aer_tube_tilt_continuous R n m S U k tube.
have l0 := @aer_tube_weight_nonnegative R n m S U Xi D curved.
have cl := @aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh.
have err := @aer_tube_weight_error R n m S U k tube Xi D curved tensor flat mn P smooth.
split.
- exact (@aer_image_set_comparison R n m U V var p P op smooth A c mn sheets
    M M0 bound S maps proper B compactB bs e l e0 ce l0 cl K err).
exact (@aer_image_comparison R n m U V var p P op smooth A c mn sheets
  M M0 bound S maps proper B compactB bs e l e0 ce l0 cl K err).
Qed.
End TubeComparison.
