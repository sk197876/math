(** Allard (1972), 4.3(3), printed p. 435, for M = U = R^n; blueprint al:4.3.
    If ‖δV‖ is a Radon measure, the derivative ‖δV‖ / ‖V‖ of Federer 2.9.1
    along centred closed balls exists and is finite at ‖V‖ almost all
    points, where ‖δV‖ B(x, r) / ‖V‖ B(x, r) converges to it as r → 0+
    ([allard_4_3_3_finite]); it is ‖V‖ measurable ([allard_4_3_3_measurable]);
    and ‖δV‖(B) = ∫_B ‖δV‖ / ‖V‖ d‖V‖ + ‖δV‖_sing(B) for Borel sets B, with
    ‖δV‖_sing = ‖δV‖ restricted to {x : ‖δV‖ / ‖V‖(x) = ∞}
    ([allard_4_3_3_decomposition]). The centred closed balls form a ‖V‖
    Vitali relation (Federer 2.8.18, p. 152), and the assertions follow from
    Federer 2.9.5–2.9.7, pp. 154–156, and 2.9.15, p. 160; the open set of
    points with a ‖V‖ null centred ball is ‖δV‖ null. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates HomInner Bilinear InnerProductUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  BorelRegularMeasureUP RadonBorelRegularity RadonMeasureUP TopologicalBorel
  MetricClosedBalls EuclideanClosedBallCompact ProperMetricMeasureBounds
  CoveringFamilyUP CoveringRelationUP CenteredBallRelations CenteredBallVitali
  EuclideanMetricSeparability EuclideanDirectionalLimitation
  DirectionalLimitationUP MeasureDerivationContext MeasureDerivates
  DerivationExistence DerivationMeasurable DerivationIntegral
  CenteredMeasureDecomposition CenteredRatioInfinity CenteredDensityGeometry
  NullBallLocus AbsoluteContinuousPart MeasureSubsetIntegral PartialFunctionUP
  CompactSupportUniformBound PositiveRadiusLimits MeasurableFunctionUP
  ExtendedRealOrderTopology MeasureSplit.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariation AllardFirstVariationFunctional
  AllardDensityIdentification.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Derivative.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hBn).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GB := (grassmann_bundle R n k).
Local Notation CB := (@centered_closed_ball_relation R RnM).
Local Notation dvi := (@simplified_first_variation_integrand R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation spt g := (closure [set y : RnM | g y <> (0 : Rn)]).

(** Source for [euclidean_radon_centered_vitali]: Federer 2.8.18, p. 152,
    as applied in 2.8.17 and 3.2.26(2), p. 261: the centred closed balls
    form a Vitali relation for every Borel regular measure over R^n that is
    finite on bounded sets. Supporting lemma. *)
Lemma euclidean_radon_centered_vitali (mu : set RnM -> \bar R) :
  is_measure mu -> is_borel_regular_measure mu ->
  (forall A : set RnM, metric_set_bounded A -> (mu A < +oo)%E) ->
  is_vitali_relation mu CB.
Proof.
move=> hMu hRegular hFinite.
have hContext : is_covering_theory_context (covering_relation_image CB setT) mu.
  constructor.
  - exact hMu.
  - move=> B [x [_ [r [hr ->]]]]; exact: metric_closed_ball_closed.
  - move=> U hU; exact: (@borel_regular_open_measurable R RnM mu hRegular U hU).
  - exact: hFinite.
have hThird : (0 < ((1 : R) / 3)%R)%R by rewrite divr_gt0 // ltr0n.
have hThirdRange : (0 < ((1 : R) / 3)%R <= 1 / 3)%R.
  by apply/andP; split; last exact: lexx.
have [zeta hDirectional] := euclidean_directional_limitation n hThirdRange.
pose C : set (set RnM) := [set setT].
have hCover : (\bigcup_(A in C) A) = setT.
  apply/seteqP; split=> x hx; first exact I.
  by exists setT.
have hLimited A : C A ->
    exists (xi : \bar R) (eta : R) (k : nat),
      is_directionally_limited_at A xi eta k.
  move=> hA; change (A = setT) in hA; rewrite hA.
  by exists +oo%E, (1 / 3)%R, zeta.
exact: (@federer_2_8_18 R RnM mu C hContext (@euclidean_metric_separable R n)
  (countable1 setT) hCover hLimited).
Qed.

(** Source for [radon_derivation_measure]: Federer 2.9.1, p. 152: a Radon
    measure over R^n is Borel regular and finite on bounded sets.
    Supporting lemma. *)
Lemma radon_derivation_measure (mu : set RnM -> \bar R) :
  is_measure mu -> is_radon_measure mu -> is_derivation_measure mu.
Proof.
move=> hm hr; constructor=> //; first exact: radon_borel_regular.
apply: (compact_balls_measure_bounded_finite hm _ (radon_compact_finite hr)).
by move=> a r _; exact: euclidean_closed_metric_ball_compact.
Qed.

(** Source for [radon_derivation_context]: Federer 2.9.1, p. 152, with
    2.8.18: a Radon measure over R^n with the centred closed balls is a
    standing context for differentiation. Supporting lemma. *)
Lemma radon_derivation_context (mu : set RnM -> \bar R) :
  is_measure mu -> is_radon_measure mu -> is_measure_derivation_context mu CB.
Proof.
move=> hm hr; have hd := radon_derivation_measure hm hr.
constructor=> //.
exact: (euclidean_radon_centered_vitali hm (derivation_measure_borel_regular hd)
  (derivation_measure_bounded_finite hd)).
Qed.

(** Source for [euclidean_centered_density_geometry]: Federer 2.9.15,
    p. 160, second alternative: R^n is separable and directionally limited.
    Supporting lemma. *)
Lemma euclidean_centered_density_geometry (mu : set RnM -> \bar R) :
  is_centered_density_geometry mu.
Proof.
right; split; first exact: (@euclidean_metric_separable R n).
have hThirdRange : (0 < ((1 : R) / 3)%R <= 1 / 3)%R.
  by apply/andP; split; [rewrite divr_gt0 // ltr0n | exact: lexx].
have [zeta hDirectional] := euclidean_directional_limitation n hThirdRange.
exists [set setT]; split; first exact: countable1.
split.
- by apply/seteqP; split=> x hx; [exact I | exists setT].
- move=> A hA; change (A = setT) in hA; rewrite hA.
  by exists +oo%E, (1 / 3)%R, zeta.
Qed.

(** Source for [first_variation_density]: Allard 4.3, p. 435: the
    derivative ‖δV‖ / ‖V‖ of Federer 2.9.1, p. 153, along centred closed
    balls, a partial function with values in [0, ∞]. Definition. *)
Definition first_variation_density (V : set GB -> \bar R) :
    partial_function RnM (\bar R) :=
  measure_derivate (total_first_variation V) (varifold_weight V) CB.

(** Source for [first_variation_weight_null_open]: Allard 4.2, p. 435: if
    G is open and ‖V‖(G) = 0, then ‖δV‖(G) = 0, because δV(g) is the
    integral over π^{-1}[G] of a bounded function when spt g ⊆ G.
    Supporting lemma. *)
Lemma first_variation_weight_null_open (V : set GB -> \bar R) (G : set RnM) :
  is_varifold V -> open G -> varifold_weight V G = 0%E ->
  total_first_variation V G = 0%E.
Proof.
move=> hV hG hW.
have [hm hr] := hV.
rewrite (total_first_variation_open V hG).
apply/eqP; rewrite eq_le (first_variation_open_mass_ge0 G hV) andbT.
apply: ge_ereal_sup=> _ [g [Dg [[hg hs hb] ->]]].
have hK := @first_variation_integrand_K R n k g Dg hg.
have [M [hM0 hM]] := compact_support_uniform_bound hK.
have hGo : open (pi @^-1` G).
  apply: open_comp=> // z _; exact: grassmann_bundle_point_continuous.
have hzero z : ~ (pi @^-1` G) z -> dvi Dg z <= 0.
  move=> hz; rewrite /simplified_first_variation_integrand.
  rewrite (@test_field_differential_support R n g Dg hg _
    (fun h => hz (hs _ h))).
  by rewrite (bil0l (inner_bilinear (hom_inner_productP hBn hBn hbn))).
have hle := radon_value_le_measure hm hr hK (radon_open_measurable hr hGo) hM0
  (fun z => le_trans (ler_norm _) (hM z)) hzero.
have hW' : V (pi @^-1` G) = 0%E by rewrite -hW.
by rewrite /first_variation; rewrite hW' mule0 in hle.
Qed.

Section Radon.
Variable V : set GB -> \bar R.
Hypothesis hV : is_varifold V.
Hypothesis hdr : is_radon_measure (total_first_variation V).

Let hWm : is_measure (varifold_weight V) := (allard_3_1 hV).1.
Let hWr : is_radon_measure (varifold_weight V) := (allard_3_1 hV).2.
Let hctx : is_measure_derivation_context (varifold_weight V) CB :=
  radon_derivation_context hWm hWr.
Let hWd : is_derivation_measure (varifold_weight V) :=
  radon_derivation_measure hWm hWr.
Let hpm : is_measure (total_first_variation V) :=
  total_first_variation_is_measure hV.
Let hpsi : is_derivation_measure (total_first_variation V) :=
  radon_derivation_measure hpm hdr.

(** Source for [allard_4_3_3_finite]: Allard 4.3, p. 435, with Federer
    2.9.5, p. 154: for ‖V‖ almost all x, ‖δV‖ / ‖V‖(x) is a nonnegative
    real number q, and ‖δV‖ B(x, r) / ‖V‖ B(x, r) → q as r → 0+.
    Direct formalisation. *)
Theorem allard_4_3_3_finite :
  measure_almost_everywhere (varifold_weight V) [set x | exists q : R,
    [/\ 0 <= q, partial_function_graph (first_variation_density V) x q%:E,
      positive_radius_upper_limit (fun r => (total_first_variation V
        (metric_closed_ball x r) / varifold_weight V
          (metric_closed_ball x r))%E) =
        q%:E &
      positive_radius_lower_limit (fun r => (total_first_variation V
        (metric_closed_ball x r) / varifold_weight V
          (metric_closed_ball x r))%E) =
        q%:E]].
Proof.
have h := federer_2_9_5 hctx hpsi.
apply: (measure_almost_everywhere_mono hWm _ h)=> x [y [hy [hy0 hyf]]].
have hfin : y \is a fin_num by rewrite ge0_fin_numE.
exists (fine y); rewrite fineK //.
have [hu hl] := allard_centered_finite_derivate_radius_limits hWd
  (ltac:(by rewrite fineK) : partial_function_graph
    (first_variation_density V) x
    (fine y)%:E).
split=> //; first by rewrite -lee_fin fineK.
- by rewrite fineK in hu.
- by rewrite fineK in hl.
Qed.

(** Source for [allard_4_3_3_singular_null]: Allard 4.3, p. 435: the set
    where ‖δV‖ / ‖V‖ = ∞ is ‖V‖ null. Direct formalisation. *)
Lemma allard_4_3_3_singular_null :
  varifold_weight V
    [set x | partial_function_graph (first_variation_density V) x +oo%E] = 0%E.
Proof.
have h := allard_4_3_3_finite.
apply: (measure_null_subset hWm _ h)=> x hx [q [_ hq _ _]].
by have := partial_function_single_valued hx hq.
Qed.

(** Source for [allard_4_3_3_measurable]: Allard 4.3, p. 435, with Federer
    2.9.6, p. 155: ‖δV‖ / ‖V‖ is ‖V‖ measurable. Direct formalisation. *)
Theorem allard_4_3_3_measurable :
  @is_measure_measurable_function R RnM (extended_real_line R)
    (varifold_weight V)
    (first_variation_density V).
Proof. exact: (federer_2_9_6 hctx hpsi). Qed.

(** Source for [allard_4_3_3_null_balls]: Federer 2.9.15, p. 160: the open
    set of points with a ‖V‖ null centred closed ball is ‖δV‖ null.
    Supporting lemma. *)
Lemma allard_4_3_3_null_balls :
  total_first_variation V (measure_null_ball_points (varifold_weight V)) = 0%E.
Proof.
apply: first_variation_weight_null_open=> //.
- exact: measure_null_ball_points_open hWm.
- exact: measure_null_ball_points_null hctx.
Qed.

(** Source for [allard_4_3_3_decomposition]: Allard 4.3(3), p. 435, with
    Federer 2.9.7, p. 156, and 2.9.15, p. 160: for every Borel set B,
    ‖δV‖(B) = ∫_B ‖δV‖ / ‖V‖ d‖V‖ + ‖δV‖(B ∩ {x : ‖δV‖ / ‖V‖(x) = ∞}).
    Direct formalisation. *)
Theorem allard_4_3_3_decomposition (B : set RnM) : borel_set B ->
  exists a : \bar R,
    is_measure_subset_integral (varifold_weight V) B
      (first_variation_density V) a /\
    total_first_variation V B = (a + total_first_variation V
      (B `&` [set x | partial_function_graph (first_variation_density V)
        x +oo%E]))%E.
Proof.
move=> hB.
pose W := measure_infinite_centered_density_points (total_first_variation V)
  (varifold_weight V).
pose P := measure_null_ball_points (varifold_weight V).
have [hWb [hPo hcp]] := federer_2_9_15 hctx hpsi
  (euclidean_centered_density_geometry (varifold_weight V)).
have hWset : [set x | partial_function_graph (first_variation_density V)
  x +oo%E] = W.
  apply/seteqP; split=> x hx.
  - exact: (@infinite_centered_density_derivate R RnM (varifold_weight V)
      (total_first_variation V) x hWd).2 hx.
  - exact: (@infinite_centered_density_derivate R RnM (varifold_weight V)
      (total_first_variation V) x hWd).1 hx.
have hBm := borel_regular_borel_measurable hWm (radon_borel_regular hWm hWr) hB.
have [_ hint] := federer_2_9_7 hctx hpsi hBm.
exists (measure_continuous_part (total_first_variation V)
  (varifold_weight V) B).
split; first exact: hint.
rewrite hcp /measure_restrict hWset.
have hWPb : borel_set (W `|` P).
  have e : W `|` P = \bigcup_(j in [set: bool]) (if j then W else P).
    apply/seteqP; split=> x.
    - by case=> h; [exists true | exists false].
    - by case=> -[] _ h; [left|right].
  rewrite e; apply: borel_set_countable_union; first exact: countableP.
  by case=> _ //; exact: open_borel_set.
have hWPm := borel_regular_borel_measurable hpm
  (radon_borel_regular hpm hdr) hWPb.
rewrite (hWPm B).
have e1 : B `\` (W `|` P) = ~` (W `|` P) `&` B by rewrite setDE setIC.
rewrite e1 addeC; congr (_ + _)%E.
apply/eqP; rewrite eq_le; apply/andP; split.
- have hsub : B `&` (W `|` P) `<=` (B `&` W) `|` P.
    by move=> x [hx [hw|hp]]; [left|right].
  apply: le_trans (measure_binary_cover hpm hsub) _.
  by rewrite allard_4_3_3_null_balls adde0.
- apply: (measure_mono hpm)=> x [hx hw]; split=> //; by left.
Qed.

End Radon.
End Derivative.
