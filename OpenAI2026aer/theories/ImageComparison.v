(** OpenAI (2026), Lemma 2.3(4), blueprint lt:jacobian.
    Compare the projected mass with the integral of the count. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  HausdorffMeasure MeasureUP MeasureIntegralUP ExtendedRealOrderTopology
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From Federer Require Import MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
From Allard Require Import AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalLimitStationary.
From OpenAI2026aer Require Import BorelJacobian.

From Federer Require Import MeasureIntegralGraphEquivalence RealTotalCharacteristicBounds
  MeasureSummableFiniteValues SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed CharacteristicBorel MeasurableRealEmbedding
  MeasureNonnegativeLowerIntegral MeasureIntegralBounds MeasureIntegralUniqueness MeasurableFunctionUP NonnegativeSum RealMetricBackground
  EuclideanLinearJacobian.
From Allard Require Import AllardImageVarifoldMaps AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import LocalArea FibreCount.
From OpenAI2026aer Require Import ProjectionMass CountIntegral.

From Federer Require Import RealTotalMeasurabilityProjection BVCurveMeasurable SummableRealArithmetic.
From OpenAI2026aer Require Import FiniteCount RealIntegrals SignedArea WeightedImage.
From Federer Require Import MeasureDensity PushforwardMeasurableSets.
From mathcomp Require Import normedtype.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ImageComparison.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation pos := (fun z : L => pt (inc z)).
Hypothesis var : allard_local_varifold V.
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation nu := (measure_pushforward p mu).
Local Notation J := (@image_bundle_jacobian R n m D).
Local Notation F := (fun z : L => p (pos z)).
Hypotheses (op : open U) (smooth : is_norm_class_one_field N N U p D).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation count := (@aer_fibre_count R X X p A c).
Hypotheses (mn : (m <= n)%N) (sheets : aer_sheets V A c).
Variable M : R.
Hypotheses (M0 : (0 < M)%R) (bound : forall z : L, (J (inc z) <= M)%R).
Variable S : set X.
Hypotheses (maps : forall x, U x -> S (p x))
  (proper : @aer_proper_on_support R n m U V p S).
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Variable B : set X.
Hypotheses (compactB : compact B) (bs : B `<=` S).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Variables (e l : L -> line).
Hypotheses (e0 : forall z, 0 <= e z) (ce : continuous e)
  (l0 : forall z, 0 <= l z) (cl : continuous l).
Variable K : R.
Hypothesis err : forall z, `|J (inc z) - 1| <= K * (e z + l z).

(** Source for [aer_image_weight_integral]: blueprint st:measures,
    eq:st:measures. Properness is required only on the support. *)
Lemma aer_image_weight_integral (g : X -> line) (C : R) (w : L -> line) :
  is_borel_function g -> 0 <= C -> (forall y, `|g y| <= C) ->
  (forall y, ~ B y -> g y = 0) -> (forall z, 0 <= w z) -> continuous w ->
  exists d : R, int V (fun z => g (F z) * w z) d /\ int (proj w) g d.
Proof.
move=> bg c0 high off w0 cw.
have ct := @aer_projected_continuous R n m U p D smooth.
have cmp := @proper B compactB bs.
have pre := @allard_local_compact_preimage R n m U _ cmp
  (fun x hx => hx.1.1).
apply: (@aer_weighted_test R [the topologicalType of L] X V var.1 var.2
  F ct w w0 cw _ pre g C bg c0 high)=> z sz nz.
split; first exact (@aer_bundle_support R n m U V var z sz).
apply: contrapT=> out.
by rewrite (off _ out) eqxx in nz.
Qed.

(** Source for [aer_image_comparison]: blueprint lt:jacobian,
    item:lt:jac:compare, second inequality. The test can be any
    bounded Borel function vanishing off B. *)
Theorem aer_image_comparison (g : X -> line) C :
  is_borel_function g -> 0 <= C -> (forall y, `|g y| <= C) ->
  (forall y, ~ B y -> g y = 0) ->
  exists a b d t : R, [ /\ int nu g a, int H (fun y => g y * fine (count y)) b,
    int (proj e) (fun y => `|g y|) d, int (proj l) (fun y => `|g y|) t &
    `|a-b| <= K * (d+t) ].
Proof.
move=> bg c0 high off.
have bb := closed_borel_set (compact_closed (@metric_hausdorff R X) compactB).
have finite := @aer_projected_mass_finite R n m U V var p S B B proper compactB bs
  (@subset_refl X B).
have [a [b [i j compare]]] := @aer_area_comparison R n m U V var p D op smooth
  A c mn sheets M M0 bound S maps proper B C bb finite c0 g bg high off
  (fun z => e z + l z) K err.
pose f := fun y => (`|g y| : line).
have norm : continuous (fun x : line => (`|x| : line)).
  change (continuous (fun x : R^o => `|x|)).
  exact: norm_continuous.
have bf : is_borel_function f := borel_function_composition bg (continuous_borel_function norm).
have fc y : `|f y| <= C by rewrite /f (ger0_norm (normr_ge0 _)).
have f0 y : ~ B y -> f y = 0 by move=> out; rewrite /f (off _ out) normr0.
have [d [idv ide]] := aer_image_weight_integral bf c0 fc f0 e0 ce.
have [t [itv itl]] := aer_image_weight_integral bf c0 fc f0 l0 cl.
exists a,b,d,t; split=> //.
apply: compare.
have hi := real_total_integral_add var.1 idv itv.
have eqn : (fun z : L => `|g (F z)| * (e z + l z)) =
    (fun z => f (F z) * e z + f (F z) * l z).
  by apply: funext=> z; rewrite mulrDr.
by rewrite eqn.
Qed.
(** Source for [aer_image_set_comparison]: blueprint lt:jacobian,
    item:lt:jac:compare, first inequality. Take the characteristic
    function of a Borel subset of B. *)
Theorem aer_image_set_comparison (P : set X) :
  borel_set P -> P `<=` B ->
  exists a b d t : R, [ /\ nu P = a%:E,
    is_measure_integral H (partial_function_total (fun y =>
      (((@CharacteristicFunction.value R X P y)%:E * count y)%E : extended_real_line R))) b%:E,
    proj e P = d%:E, proj l P = t%:E & `|a-b| <= K * (d+t) ].
Proof.
move=> bp pb.
pose g := (@CharacteristicFunction.value R X P).
have law := @CharacteristicFunction.laws R X P.
have bg := (@borel_iff_characteristic_borel R X P).1 bp.
have abs y : `|g y| = g y.
  case: (pselect (P y))=> py.
  - by rewrite /g (characteristic_on_set law py) normr1.
  by rewrite /g (characteristic_off_set law py) normr0.
have gc y : `|g y| <= 1.
  rewrite abs /g; case: (pselect (P y))=> py.
  - by rewrite (characteristic_on_set law py).
  by rewrite (characteristic_off_set law py) ler01.
have off y : ~ B y -> g y = 0.
  move=> out; apply: (characteristic_off_set law)=> py; exact: out (pb _ py).
have [a [b [d [t [i j h u le]]]]] := aer_image_comparison bg ler01 gc off.
have same : (fun y => `|g y|) = g := funext abs.
rewrite -/g same in h u.
have ct := @aer_projected_continuous R n m U p D smooth.
have mnu : is_measure nu := measure_pushforward_is_measure p (local_varifold_weight_is_measure var).
have np : measure_measurable nu P.
  exact: (@pushforward_measurable_from_preimage R L X V F P
    (@aer_projected_measurable R n m U V var p D smooth P bp)).
have value (w : L -> line) r : (forall z, 0 <= w z) -> continuous w ->
    int (proj w) g r -> proj w P = r%:E.
  move=> w0 cw test.
  have measw := @aer_weighted_image_measure R [the topologicalType of L] X V var.1 F w w0.
  have mw := @aer_weighted_image_borel R [the topologicalType of L] X V var.1 var.2
    F ct w w0 P bp.
  exact: (measure_integral_unique (aer_characteristic_integral measw mw) test).
exists a,b,d,t; split=> //.
- exact: (measure_integral_unique (aer_characteristic_integral mnu np) i).
- have fin := @aer_projected_mass_finite R n m U V var p S P B proper compactB bs pb.
  have [r [_ ri _]] := @aer_count_integral_finite R n m U V var p D op smooth
    A c mn sheets M M0 bound P bp fin.
  have ae := @aer_count_finite_ae R n m U V var p D op smooth A c mn sheets
    M M0 bound S maps proper.
  have hm := @hausdorff_measure_is_measure R X m.
  have fc : measure_almost_everywhere H [set y | count y \is a fin_num].
    apply: (measure_almost_everywhere_mono hm _ ae)=> y hy.
    by rewrite /= ge0_fin_numE //; exact: aer_fibre_count_nonnegative.
  by rewrite -(measure_integral_unique (aer_finite_density_integral hm fc ri) j).
- exact: (value e d e0 ce h).
exact: (value l t l0 cl u).
Qed.
End ImageComparison.
