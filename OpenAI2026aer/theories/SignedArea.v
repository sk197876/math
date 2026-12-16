(** OpenAI (2026), Lemma 2.3(4), blueprint lt:jacobian.
    The area formula for a signed Borel test on the base. *)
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
From OpenAI2026aer Require Import FiniteCount RealIntegrals.
From mathcomp Require Import normedtype.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedArea.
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
Variable C : R.
Hypotheses (bb : borel_set B) (finite : (nu B < +oo)%E) (C0 : 0 <= C).

(** Source for [aer_bounded_positive_area]: blueprint lt:jacobian,
    item:lt:jac:compare. Finiteness of the projected mass on B
    and the bound on J give summability of the integrand. *)
Lemma aer_bounded_positive_area (g : X -> line) :
  is_borel_function g -> (forall y, 0 <= g y <= C) -> (forall y, ~ B y -> g y = 0) ->
  exists a : R, int V (fun z => g (F z) * J (inc z)) a /\
    int H (fun y => g y * fine (count y)) a.
Proof.
move=> bg rangeg off.
pose t := fun y => ((g y)%:E : extended_real_line R).
pose f := fun z : L => g (F z) * J (inc z).
have bt : is_borel_function t :=
  borel_function_composition bg (continuous_borel_function (@real_extended_embedding_continuous R)).
have t0 y : (0 <= t y)%E by rewrite /t lee_fin; exact: (andP (rangeg y)).1.
have [r [source target]] := @aer_area_formula R n m U V p D smooth op t bt t0 A c mn var sheets.
have i : is_measure_integral V (real_total_integrand f) r.
  apply: (@measure_integral_graph_equivalent R L V _ _ _ _ source)=> z u.
  by rewrite real_total_integrand_graph /f EFinM.
have pre := @aer_projected_measurable R n m U V var p D smooth B bb.
have high z : (F @^-1` B) z -> `|f z| <= C*M.
  move=> _; have j0 : 0 <= J (inc z) := euclidean_linear_jacobian_nonnegative _ _.
  have /andP [g0 gc] := rangeg (F z).
  rewrite /f normrM (ger0_norm g0) (ger0_norm j0).
  exact: (ler_pM g0 j0 gc (bound z)).
have vanish z : ~ (F @^-1` B) z -> f z = 0 by move=> out; rewrite /f (off _ out) mul0r.
have [a integral] := @aer_bounded_supported R L V var.1 f _ (C*M)
  pre finite (mulr_ge0 C0 (ltW M0)) (real_total_measurability_projection var.1 i.1) high vanish.
have eqr := measure_integral_unique i integral.
exists a; split=> //.
rewrite eqr in target.
have ae := @aer_count_finite_ae R n m U V var p D op smooth A c mn sheets
  M M0 bound S maps proper.
have hm := @hausdorff_measure_is_measure R X m.
apply: (@aer_finite_density_integral R X H hm g count a _ target).
apply: (measure_almost_everywhere_mono hm _ ae)=> y hy.
by rewrite /= ge0_fin_numE //; exact: aer_fibre_count_nonnegative.
Qed.
Variable g : X -> line.
Hypotheses (bg : is_borel_function g) (high : forall y, `|g y| <= C)
  (off : forall y, ~ B y -> g y = 0).

(** Source for [aer_signed_area]: blueprint lt:jacobian,
    item:lt:jac:compare, penultimate display. Subtract the area
    identities for the positive and the negative part of the test. *)
Theorem aer_signed_area :
  exists a : R, int V (fun z => g (F z) * J (inc z)) a /\
    int H (fun y => g y * fine (count y)) a.
Proof.
pose u := fun y : line => (Num.max 0 y : line).
pose v := fun y : line => (Num.max 0 (-y) : line).
have cu : continuous u.
  change (continuous (fun y : R^o => Num.max 0 y)).
  move=> y; apply: (@continuous_max R [the topologicalType of R^o] (fun _ => 0) id y);
    [exact: cvg_cst | exact: cvg_id].
have cv : continuous v.
  change (continuous (fun y : R^o => Num.max 0 (-y))).
  move=> y; apply: (@continuous_max R [the topologicalType of R^o] (fun _ => 0)
    (fun z => -z) y); first exact: cvg_cst.
  exact: cvgN cvg_id.
have up y : 0 <= u (g y) <= C.
  have h := high y; rewrite ler_norml in h.
  by rewrite /u le_max lexx ge_max C0 (andP h).2.
have down y : 0 <= v (g y) <= C.
  have h := high y; rewrite ler_norml in h.
  by rewrite /v le_max lexx ge_max C0 lerNl (andP h).1.
have u0 y : ~ B y -> u (g y) = 0 by move=> out; rewrite /u (@off y out) maxxx.
have v0 y : ~ B y -> v (g y) = 0 by move=> out; rewrite /v (@off y out) oppr0 maxxx.
have [a [i j]] := aer_bounded_positive_area
  (borel_function_composition bg (continuous_borel_function cu)) up u0.
have [b [k l]] := aer_bounded_positive_area
  (borel_function_composition bg (continuous_borel_function cv)) down v0.
have parts x : u x - v x = x.
  rewrite /u /v; case: (lerP 0 x)=> h.
  - by case: (lerP 0 (-x))=> hx; lra.
  by case: (lerP 0 (-x))=> hx; lra.
have isrc := real_total_integral_subtract var.1 i k.
have itgt := real_total_integral_subtract (@hausdorff_measure_is_measure R X m) j l.
exists (a-b); split.
- have same : (fun z : L => (u \o g) (F z) * J (inc z) - (v \o g) (F z) * J (inc z)) =
      (fun z => g (F z) * J (inc z)).
    by apply: funext=> z; rewrite -mulrBl /= parts.
  by rewrite -same.
have same : (fun y => (u \o g) y * fine (count y) - (v \o g) y * fine (count y)) =
    (fun y => g y * fine (count y)).
  by apply: funext=> y; rewrite -mulrBl /= parts.
by rewrite -same.
Qed.
(** Source for [aer_projected_integral]: blueprint st:measures,
    eq:st:measures. Test the projected measure on the base. *)
Theorem aer_projected_integral :
  exists b : R, int V (fun z => g (F z)) b /\ int nu g b.
Proof.
have pre := @aer_projected_measurable R n m U V var p D smooth B bb.
have ct := @aer_projected_continuous R n m U p D smooth.
have meas := borel_map_measure_measurable var.1 (radon_borel_regular var.1 var.2)
  (borel_function_composition (continuous_borel_function ct) bg).
have [b ib] := @aer_bounded_supported R L V var.1 (g \o F) _ C pre finite C0 meas
  (fun z _ => high (F z)) (fun z hz => @off (F z) hz).
exists b; split=> //.
exact: (@aer_real_pushforward R L V var.1 X F g b ib).
Qed.

(** Source for [aer_area_comparison]: blueprint lt:jacobian,
    item:lt:jac:compare. Keep the error integral on the bundle.
    Its weight is the sum of the tilt and the reference weight. *)
Theorem aer_area_comparison (w : L -> R) (K : R) :
  (forall z, `|J (inc z) - 1| <= K * w z) ->
  exists a b : R, [ /\ int nu g a, int H (fun y => g y * fine (count y)) b &
    forall d, int V (fun z => `|g (F z)| * w z) d -> `|a-b| <= K*d ].
Proof.
move=> err.
have [a [i j]] := aer_projected_integral.
have [b [k l]] := aer_signed_area.
exists a,b; split=> // d di.
exact: (@aer_real_integral_discrepancy R L V var.1 (g \o F)
  (fun z => J (inc z)) w a b d K i k di err).
Qed.
End SignedArea.
