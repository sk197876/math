(** OpenAI (2026), Lemma 5.1. Borel sets of high charge. *)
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
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea
  DensityComparison ExcessSheetArea ExcessSheetTest ExcessJacobian
  ExcessHull ExcessTiltException.
From Federer Require Import LipschitzUP MeasureSupport.
From Allard Require Import AllardLocalFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSheetSplit.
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


Variables (q : nat) (a L0 : R).
Local Notation h := (2*L0^+m*a).
Local Notation J0 := (M+2*M^+2*k^+2).
Local Notation carrier := ((U `&` measure_support (@local_varifold_weight R n m U V))
  `&` (p @^-1` B)).
Hypotheses (qp : (0 < q)%N) (ap : 0 < a) (lp : 0 < L0)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E)
  (lip : @is_metric_lipschitz_bound R X X carrier p L0)
  (fb : (Ha B < +oo)%E).

(** Source for [aer_excess_sheet_split]: blueprint ex:bottom.
    Separate the high counts and the high tilts. On their
    complement integrate the signed Jacobian estimate over
    the bundle with the original curvature weight. *)
Theorem aer_excess_sheet_split :
    exists S1 S2, [ /\ borel_set S1 /\ S1 `<=` B, borel_set S2 /\ S2 `<=` B,
      (forall Z, borel_set Z -> Z `<=` S1 ->
        (q.+1%:R%:E * Ha Z <= nu Z + K%:E * (proj e Z + proj l Z))%E),
      aer_excess_exceptional Ha (proj e) a S2 &
      forall Z, borel_set Z -> Z `<=` B `\` (S1 `|` S2) ->
        ((2:R)%:E * nu Z <= (2*q%:R)%:E * Ha Z +
          (1+h)%:E * proj e Z + J0%:E * proj l Z)%E ].
Proof.
have bb := closed_borel_set (compact_closed (@metric_hausdorff R X) compactB).
have cmp := (aer_density_comparison tube high mn tensor dh flat integral proper
  compactB bs smooth).1.
have [var [c [A [posc inside measurable rect expansion]]]] := integral.
have sheets : aer_sheets V A c by constructor.
have op := aer_tube_open tube.
have [S1 [b1 inc1 upper lower]] :=
  @aer_excess_sheet_count R n m U V A c op var sheets p P smooth mn B q bb fb qp.
have ck := @proper B compactB bs.
have ku : carrier `<=` U by move=> x [[ux _] _].
have en := aer_tube_tilt_nonnegative tube.
have [S2 [b2 inc2 pay bound]] := @aer_excess_tilt_exception R n m U V mn op
  integral carrier ck ku p L0 a B e stationary lip lp ap en (@subset_refl X carrier) bb fb.
exists S1,S2; split=> //.
- move=> Z bz zs.
  have [u [v [d [t [mu iv md mt err]]]]] := cmp Z bz (subset_trans zs inc1).
  have le := upper Z v%:E bz zs iv.
  apply: (le_trans le).
  rewrite mu md mt.
  have hi : v <= u + K*(d+t).
    by rewrite -lerBlDl; apply: (le_trans (ler_norm _)); rewrite distrC.
  by rewrite -lee_fin EFinD EFinM [(_ + _)%:E]EFinD in hi.
move=> Z bz inside0.
have zb : Z `<=` B by move=> x zx; exact (inside0 x zx).1.
have zs : Z `<=` B `\` S1.
  move=> x zx; have [bx out] := inside0 x zx.
  by split=> // sx; apply: out; left.
have [u [v [d [t [mu iv md mt err]]]]] := cmp Z bz zb.
have le := lower Z v%:E bz zs iv.
have ae : measure_almost_everywhere V [set z : L | Z (F z) -> e z <= h].
  apply: (measure_almost_everywhere_mono var.1 _ bound)=> z low zz.
  have [bz0 out] := inside0 (F z) zz.
  apply: low; split=> //; move=> sz; apply: out; by right.
have jac := @aer_excess_jacobian R n m S U k tube Xi D curved tensor flat mn P smooth.
have sum := @aer_excess_sheet_area R n m U V A c op var sheets p P smooth mn Z v bz iv.
have ml := @aer_projected_measurable R n m U V var p P smooth Z bz.
have signed := @aer_excess_sheet_test R L X V F Z var.1 var.2 ml
  e l (fun z => image_bundle_jacobian P (inc z)) J0 h u v d t en
  (@aer_tube_tilt_continuous R n m S U k tube)
  (@aer_tube_weight_nonnegative R n m S U Xi D curved)
  (@aer_tube_weight_continuous R n m S U k tube Xi D curved high tensor dh)
  jac ae mu md mt sum.
have two : (0 <= (2:R)%:E)%E by rewrite lee_fin ler0n.
have up := lee_wpmul2l two le.
rewrite muleA -EFinM in up.
rewrite mu md mt; apply: (le_trans _ (leeD (leeD up (lexx _)) (lexx _))).
by rewrite -!EFinM -!EFinD lee_fin; lra.
Qed.
End ExcessSheetSplit.
