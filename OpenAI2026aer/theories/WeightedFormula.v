(** OpenAI (2026), Lemma 2.7. The area formula for a Borel
    test of the base and a Borel test of the height. *)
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
From OpenAI2026aer Require Import DensityCount CountAgreement DensityEntries WeightedLocalArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedFormula.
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
Local Notation line := (real_line_metric R).
Local Notation full := (extended_real_line R).
Variable u : X -> line.
Hypotheses (bu : is_borel_function u) (unit : forall x, 0 <= u x <= 1).
Local Notation Nu := (@aer_density_weighted_count R n m U V p D u).
Local Notation N0 := (@aer_density_count R n m U V p D).
Local Notation Ju z := (u (pos z)*J (inc z)).

(** Source for [aer_weighted_formula]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The source integrand uses
    the differential on the open domain of the projection. *)
Theorem aer_weighted_formula (g : X -> full) :
  is_borel_function g -> (forall y, (0 <= g y)%E) ->
  exists a,
    is_measure_integral V (partial_function_total
      (fun z : L => ((g (F z) * (Ju z)%:E)%E : full))) a /\
    is_measure_integral H (partial_function_total
      (fun y => ((g y * Nu y)%E : full))) a.
Proof.
move=> bg g0.
have [v [bv v0 form]] := aer_borel_jacobian_weight m smooth op bg g0.
have [a [source target]] := @aer_weighted_local_area R n m U V A c p D mn op
  var sheets smooth g v bv v0 g0 (fun x T ux => @form (x,T) ux) u bu unit.
exists a; split=> //.
apply: (@measure_integral_graph_equivalent R L V _ _ _ _ source)=> z t.
by rewrite /= (form _ (set_valP z)) EFinM muleCA.
Qed.

Variable M : R.
Hypotheses (M0 : (0 < M)%R) (bound : forall z : L, (J (inc z) <= M)%R).
Variable S : set X.
Hypotheses (maps : forall x, U x -> S (p x))
  (proper : @aer_proper_on_support R n m U V p S).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable B : set X.
Variable C : R.
Hypotheses (bb : borel_set B) (finite : (nu B < +oo)%E) (C0 : 0 <= C).

(** Source for [aer_weighted_count_finite]: blueprint lt:config.
    Finiteness of the scalar count on almost every fibre is
    enough for every test of the height. *)
Lemma aer_weighted_count_finite :
  measure_almost_everywhere H [set y | Nu y \is a fin_num].
Proof.
have ae := aer_count_finite_ae var op smooth mn sheets M0 bound maps proper.
have mh := @hausdorff_measure_is_measure R X m.
have both := measure_almost_everywhere_and mh ae (aer_count_agreement op var sheets smooth).
apply: (measure_almost_everywhere_mono mh _ both)=> y [finite_y same].
have /andP [nn hi] := aer_density_entries_bound V p D y (fun x => (andP (unit x)).2).
have h : (Nu y < +oo)%E by apply: (le_lt_trans hi); rewrite same.
by rewrite /= ge0_fin_numE.
Qed.
(** Source for [aer_weighted_positive]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Finiteness of the projected mass on B
    and the bound on J give summability of the integrand. *)
Lemma aer_weighted_positive (g : X -> line) :
  is_borel_function g -> (forall y, 0 <= g y <= C) -> (forall y, ~ B y -> g y = 0) ->
  exists a : R, int V (fun z => g (F z) * Ju z) a /\
    int H (fun y => g y * fine (Nu y)) a.
Proof.
move=> bg rangeg off.
pose t := fun y => ((g y)%:E : extended_real_line R).
pose f := fun z : L => g (F z) * Ju z.
have bt : is_borel_function t :=
  borel_function_composition bg (continuous_borel_function (@real_extended_embedding_continuous R)).
have t0 y : (0 <= t y)%E by rewrite /t lee_fin; exact: (andP (rangeg y)).1.
have [r [source target]] := aer_weighted_formula bt t0.
have i : is_measure_integral V (real_total_integrand f) r.
  apply: (@measure_integral_graph_equivalent R L V _ _ _ _ source)=> z s.
  by rewrite real_total_integrand_graph /f EFinM.
have pre := @aer_projected_measurable R n m U V var p D smooth B bb.
have high z : (F @^-1` B) z -> `|f z| <= C*M.
  move=> _; have j0 : 0 <= J (inc z) := euclidean_linear_jacobian_nonnegative _ _.
  have /andP [un uh] := unit (pos z).
  have pn := mulr_ge0 un j0.
  have le : Ju z <= M by apply: (le_trans _ (bound z)); exact: ler_piMl j0 uh.
  have /andP [g0 gc] := rangeg (F z).
  rewrite /f normrM (ger0_norm g0) (ger0_norm pn).
  exact: (ler_pM g0 pn gc le).
have vanish z : ~ (F @^-1` B) z -> f z = 0 by move=> out; rewrite /f (off _ out) mul0r.
have [a integral] := @aer_bounded_supported R L V var.1 f _ (C*M)
  pre finite (mulr_ge0 C0 (ltW M0)) (real_total_measurability_projection var.1 i.1) high vanish.
have eqr := measure_integral_unique i integral.
exists a; split=> //.
rewrite eqr in target.
exact (@aer_finite_density_integral R X H (@hausdorff_measure_is_measure R X m)
  g Nu a aer_weighted_count_finite target).
Qed.
Variable g : X -> line.
Hypotheses (bg : is_borel_function g) (high : forall y, `|g y| <= C)
  (off : forall y, ~ B y -> g y = 0).

(** Source for [aer_weighted_signed_area]: blueprint lt:config,
    eq:lt:multiplier-oscillation. Subtract the area
    identities for the positive and the negative part of the test. *)
Theorem aer_weighted_signed_area :
  exists a : R, int V (fun z => g (F z) * Ju z) a /\
    int H (fun y => g y * fine (Nu y)) a.
Proof.
pose upward := fun y : line => (Num.max 0 y : line).
pose v := fun y : line => (Num.max 0 (-y) : line).
have cu : continuous upward.
  change (continuous (fun y : R^o => Num.max 0 y)).
  move=> y; apply: (@continuous_max R [the topologicalType of R^o] (fun _ => 0) id y);
    [exact: cvg_cst | exact: cvg_id].
have cv : continuous v.
  change (continuous (fun y : R^o => Num.max 0 (-y))).
  move=> y; apply: (@continuous_max R [the topologicalType of R^o] (fun _ => 0)
    (fun z => -z) y); first exact: cvg_cst.
  exact: cvgN cvg_id.
have up y : 0 <= upward (g y) <= C.
  have h := high y; rewrite ler_norml in h.
  by rewrite /upward le_max lexx ge_max C0 (andP h).2.
have down y : 0 <= v (g y) <= C.
  have h := high y; rewrite ler_norml in h.
  by rewrite /v le_max lexx ge_max C0 lerNl (andP h).1.
have u0 y : ~ B y -> upward (g y) = 0 by move=> out; rewrite /upward (@off y out) maxxx.
have v0 y : ~ B y -> v (g y) = 0 by move=> out; rewrite /v (@off y out) oppr0 maxxx.
have [a [i j]] := aer_weighted_positive
  (borel_function_composition bg (continuous_borel_function cu)) up u0.
have [b [k l]] := aer_weighted_positive
  (borel_function_composition bg (continuous_borel_function cv)) down v0.
have parts x : upward x - v x = x.
  rewrite /upward /v; case: (lerP 0 x)=> h.
  - by case: (lerP 0 (-x))=> hx; lra.
  by case: (lerP 0 (-x))=> hx; lra.
have isrc := real_total_integral_subtract var.1 i k.
have itgt := real_total_integral_subtract (@hausdorff_measure_is_measure R X m) j l.
exists (a-b); split.
- have same : (fun z : L => (upward \o g) (F z) * Ju z - (v \o g) (F z) * Ju z) =
      (fun z => g (F z) * Ju z).
    by apply: funext=> z; rewrite -mulrBl /= parts.
  by rewrite -same.
have same : (fun y => (upward \o g) y * fine (Nu y) - (v \o g) y * fine (Nu y)) =
    (fun y => g y * fine (Nu y)).
  by apply: funext=> y; rewrite -mulrBl /= parts.
by rewrite -same.
Qed.
End WeightedFormula.
