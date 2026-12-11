(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), second paragraph: "the regularisations,
    defined in [GT01, (7.13)], of the function
    [J ∋ t ↦ Σ_t(Dg) - τ_t(g) - f_g(t)] vanish on each compact subset of
    J for small radii. Therefore [GT01, Lemma 7.2] yields (sphere:ae)."

    This file states and proves that step for an arbitrary L^1 ⌞ J
    summable function w: if ∫_J ϱ w dL^1 = 0 for every ϱ of class ∞
    with support in a compact subinterval [a, b] of J, then w = 0 at
    L^1 almost all points of J. The regularisation
    w_h(t) = ∫_J w(s) ψ_h(t - s) dL^1 s of Gilbarg and Trudinger (7.13),
    p. 147, is the integral of w against ϱ = [s ↦ ψ_h(t - s)], which is of
    class ∞ with support in [t - h, t + h] ⊆ J for t in a compact subset
    of J and h small; Lemma 7.2 of Gilbarg and Trudinger, p. 148, in the
    form [gt_7_2_lone_regularisations_vanish], then applies.

    The Gilbarg–Trudinger formalisation works on R^1 = R_n R 1, while J
    is a subset of R; the two are identified by Federer 2.6.5, pp.
    119–120 ([euclidean_one_project], [euclidean_one_embed],
    [euclidean_one_project_measure_preimage]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From mathcomp Require Import lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness InnerMetric EuclideanOneCoordinate
  EuclideanOneNormDifferential ScalarEuclideanApproximateLimits
  CompactSupportFunctionUP SmoothingKernelUP SmoothingKernelSealed
  SmoothingDilationUP SmoothingDilationSealed SmoothingDilationSmooth
  SmoothingDilationSupport ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  MeasureUP MeasureBasic MeasureAlmostUP MeasureRestriction
  MeasurePushforward InjectivePushforwardIntegral MeasurableFunctionUP
  MeasurableGraphEquivalence RestrictedFunctionMeasurability
  RealTotalMeasurabilityProjection MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  RestrictedIntegralIdentity SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability FiniteBorelProductRestriction
  TopologicalBorel EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions LebesgueScalarMeasure.
From GT2001 Require Import WeakDerivative LocalMollification
  MollificationLoneLocal.
From Kolasinski2026 Require Import HsysSpherePolar HsysSphereTestStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RestrictedSummable.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.

(** Source for [hsys_restricted_summable_subset]: Federer 2.4.9, p. 84,
    and 2.4.10, p. 85: if f is μ ⌞ A summable and B ⊆ A is μ measurable,
    then f is μ ⌞ B summable. *)
Lemma hsys_restricted_summable_subset (A B : set T) (f : T -> R) (a : R) :
  measure_measurable mu A -> measure_measurable mu B -> B `<=` A ->
  is_measure_integral (measure_restrict mu A) (real_total_integrand f) a%:E ->
  exists b : R,
    is_measure_integral (measure_restrict mu B) (real_total_integrand f) b%:E.
Proof.
move=> hA hB hBA hf.
have h1 := (restricted_integral_zero_extension_iff hm _ _ hA).1 hf.
have h1' : is_measure_integral mu
    (real_total_integrand (fun x => if `[< A x >] then f x else 0)) a%:E.
  exact: (measure_integral_graph_equivalent (hsys_zero_extension_total A f)).
have [c hc] := summable_real_absolute hm (ex_intro _ a h1').
have hmB : is_measure_measurable_function mu
    (real_total_integrand (fun x => if `[< B x >] then f x else 0)).
  have hmf := measurable_function_for_restricted_measure
    (measure_restrict_is_measure hm A) B hf.1.
  rewrite (measure_restrict_nested_subset mu hBA) in hmf.
  have hz := restricted_measurable_zero_extension hm
    (0 : extended_real_line R) hB hmf.
  exact: (measurable_function_graph_equivalent
    (hsys_zero_extension_total B f) hz).
have hle x : `|if `[< B x >] then f x else 0| <=
    `|if `[< A x >] then f x else 0|.
  case: asboolP => hx; last by rewrite normr0.
  by case: asboolP => // hxA; exfalso; exact: hxA (hBA x hx).
have [b [hb _]] := real_total_dominated_integral hm hmB hc hle.
exists b; apply: (restricted_integral_zero_extension_iff hm _ _ hB).2.
apply: (measure_integral_graph_equivalent _ hb) => x y.
by rewrite hsys_zero_extension_total.
Qed.

End RestrictedSummable.

Section Regularise.
Variable R : realType.
Local Notation X1 := (R_n R 1).
Local Notation hX1 := (@euclidean_inner_productP R 1).
Local Notation NX1 := (inner_norm hX1).
Local Notation GX1 := (inner_norm_real_norm hX1).
Local Notation T1 := (inner_metric_space hX1).
Local Notation XT1 := (real_norm_metric_space GX1).
Local Notation Leb1 := (@euclidean_lebesgue_measure R 1).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation phi1 := (@SmoothingKernel.value R 1).
Local Notation psi1 := (@SmoothingDilation.value R 1 phi1).
Local Notation J := (@hsys_interval_J R).
Local Notation emb := (@euclidean_one_embed R).
Local Notation prj := (@euclidean_one_project R).

(** Source for [hL1m]: Federer 2.5.17, p. 111: L^1 is a measure. *)
Let hL1m : is_measure L1 := lebesgue_scalar_is_measure R.
(** Source for [hLeb1m]: Federer 2.6.5, pp. 119–120: L^1 on R^1 is a
    measure. *)
Let hLeb1m : is_measure Leb1 := euclidean_lebesgue_is_measure R 1.

(** Source for [hsys_interval_one]: the copy {x ∈ R^1 : 0 < x_1 < 1} of
    J in R^1 under the identification of Federer 2.6.5, pp. 119–120. *)
Definition hsys_interval_one : set XT1 := [set x | J (prj x)].

(** Source for [hsys_one_coordinate_sub]: coordinates of differences in
    R^1 (Federer 1.1.1). *)
Lemma hsys_one_coordinate_sub (y z : X1) : prj (y - z) = prj y - prj z.
Proof. by rewrite /euclidean_one_project !ffunE. Qed.

(** Source for [hsys_one_coordinate_add]: coordinates of sums in R^1
    (Federer 1.1.1). *)
Lemma hsys_one_coordinate_add (y z : X1) : prj (y + z) = prj y + prj z.
Proof. by rewrite /euclidean_one_project !ffunE. Qed.

(** Source for [hsys_one_norm]: |x| = |x_1| for x ∈ R^1 (Federer 2.6.5,
    pp. 119–120, [euclidean_one_norm_coordinate]). *)
Lemma hsys_one_norm (y : X1) : NX1 y = `|prj y|.
Proof. exact: euclidean_one_norm_coordinate. Qed.

(** Source for [hsys_interval_one_interior]: the copy of J in R^1 is
    open. *)
Lemma hsys_interval_one_interior (x : XT1) :
  hsys_interval_one x -> norm_domain_interior NX1 hsys_interval_one x.
Proof.
rewrite /hsys_interval_one /hsys_interval_J /= => /andP[h0 h1].
exists (Num.min (prj x) (1 - prj x)); split.
  by rewrite lt_min h0 subr_gt0 h1.
move=> y; rewrite lt_min hsys_one_norm => /andP[ha hb].
rewrite /hsys_interval_one /hsys_interval_J /= hsys_one_coordinate_add.
move: ha hb; rewrite !ltr_norml => /andP[ha _] /andP[_ hb].
by apply/andP; split; lra.
Qed.

(** Source for [hsys_project_measurable]: Federer 2.6.5, pp. 119–120:
    the identification of R with R^1 carries L^1 measurable sets onto
    L^1 measurable sets of R^1 (Carathéodory's criterion 2.1.2, p. 54). *)
Lemma hsys_project_measurable (A : set R) :
  measure_measurable L1 A -> measure_measurable Leb1 (prj @^-1` A).
Proof.
move=> hA S.
rewrite !euclidean_one_embed_measure_preimage (hA (emb @^-1` S)).
congr (_ + _); congr L1; apply/seteqP; split=> t /=;
  by rewrite euclidean_one_embedK.
Qed.

(** Source for [hsys_project_pushforward]: Federer 2.6.5, pp. 119–120:
    the image of L^1 on R^1 under [x ↦ x_1] is L^1 on R. *)
Lemma hsys_project_pushforward : measure_pushforward prj Leb1 = L1.
Proof.
apply: funext => A.
exact: esym (euclidean_one_project_measure_preimage A).
Qed.

(** Source for [hsys_interval_one_measurable]: J is L^1 measurable
    (Federer 2.2.3), hence so is its copy in R^1. *)
Lemma hsys_interval_one_measurable :
  measure_measurable Leb1 (hsys_interval_one : set T1).
Proof. exact: hsys_project_measurable (@hsys_interval_J_measurable R). Qed.

(** Source for [hsys_project_integral_iff]: Federer 2.4.10, p. 85, and
    the identification of Federer 2.6.5, pp. 119–120 (3.2.6, p. 245): ∫_J G
    dL^1 is the integral of [x ↦ G(x_1)] over the copy of J in R^1. *)
Lemma hsys_project_integral_iff (G : R -> R) (a : \bar R) :
  is_measure_integral (measure_restrict L1 J) (real_total_integrand G) a <->
  is_measure_subset_integral Leb1 (hsys_interval_one : set T1)
    (real_total_integrand (fun z => G (prj z))) a.
Proof.
rewrite (restricted_integral_zero_extension_iff hL1m _ _
  (@hsys_interval_J_measurable R)).
rewrite -hsys_project_pushforward.
rewrite -(injective_pushforward_integral_iff hLeb1m _
  (can_inj (@euclidean_one_projectK R))).
rewrite /is_measure_subset_integral.
split; apply: measure_integral_graph_equivalent => x y;
  rewrite /= !partial_function_zero_extension_graph
    !real_total_integrand_graph //.
Qed.

(** Source for [hsys_one_embed_linear]: [t ↦ (t)] : R → R^1 is linear
    (Federer 2.6.5, pp. 119–120). *)
Let hsys_one_embed_linear : linear (fun t : R^o => (emb t : X1)).
Proof.
by move=> c t s; apply/ffunP => i; rewrite /euclidean_one_embed !ffunE.
Qed.

(** Source for [hsys_mollifier_class]: Gilbarg and Trudinger, §7.2,
    p. 147, and Federer 4.1.2, p. 346: for x ∈ R^1 and h > 0, the map
    [s ↦ ψ_h(x - (s))] is of class ∞ on R, as the composition of the
    smooth kernel ψ_h with an affine map (Federer 3.1.11, p. 220). *)
Lemma hsys_mollifier_class (x : X1) (e : R) : 0 < e ->
  norm_class_all_orders GS GS (fun _ => True)
    (fun s : R^o => psi1 e (x - emb s) : R^o).
Proof.
move=> he k.
pose M : Hom R^o X1 := @HomMap R R^o X1 (fun t : R^o => (emb t : X1))
  (introT (asboolP _) hsys_one_embed_linear).
have hM : norm_bounded_linear (fun t : R^o => `|t|) NX1 M.
  exists 1; split; first exact: ler01.
  move=> t; change (NX1 (emb t) <= 1 * `|t|).
  by rewrite hsys_one_norm euclidean_one_embedK mul1r.
have hfull (s : R^o) (_ : True) :
    norm_domain_interior (fun t : R^o => `|t|) (fun _ => True) s.
  exact: norm_full_domain_interior.
have hc := norm_class_constant GS GX1 x k hfull.
have hl := norm_class_linear GS GX1 k hfull hM.
have hl' := norm_class_scale (-1) hl.
have ha := norm_class_add hc hl'.
have hp := smoothing_dilation_smooth (@SmoothingKernel.laws R 1)
  (@SmoothingDilation.laws R 1 phi1) he k.
have hcomp := norm_class_composition ha hp.
have hres := norm_class_open_restriction (B := fun _ => True)
  (fun s _ => conj Logic.I Logic.I) hfull hcomp.
have -> : (fun s : R^o => psi1 e (x - emb s) : R^o) =
    (fun s => psi1 e (x + (-1) *: M s)).
  by apply: funext => s; rewrite scaleN1r.
exact: hres.
Qed.

(** Source for [hsys_mollifier_support]: Federer 4.1.2, pp. 346–347
    ([smoothing_dilation_support_radius]): ψ_h(y) ≠ 0 implies |y| < h,
    so ψ_h(x - (s)) ≠ 0 implies |x_1 - s| < h. *)
Lemma hsys_mollifier_support (x : X1) (e s : R) : 0 < e ->
  psi1 e (x - emb s) <> 0 -> `|prj x - s| < e.
Proof.
move=> he hs.
have := smoothing_dilation_support_radius (@SmoothingKernel.laws R 1)
  (@SmoothingDilation.laws R 1 phi1) he (subset_closure hs).
by rewrite /= hsys_one_norm hsys_one_coordinate_sub euclidean_one_embedK.
Qed.

(** Source for [hsys_gt_7_2_interval]: Kolasiński (2026), proof of 3.6,
    second paragraph, with Gilbarg and Trudinger, (7.13), p. 147, and
    Lemma 7.2, p. 148: if w is L^1 ⌞ J summable and ∫_J ϱ w dL^1 = 0
    whenever ϱ is of class ∞ with support in a compact interval
    [a, b] ⊆ J, then the regularisations of w vanish on each compact
    subset of J for small radii, hence w = 0 at L^1 almost all points of
    J. *)
Theorem hsys_gt_7_2_interval (w : R -> R) :
  summable_real_functions (measure_restrict L1 J) w ->
  (forall (rho : R -> R) (a b : R),
    norm_class_all_orders GS GS (fun _ => True) (rho : R^o -> R^o) ->
    0 < a -> a <= b -> b < 1 -> (forall s, ~ (a <= s <= b) -> rho s = 0) ->
    is_measure_integral (measure_restrict L1 J)
      (real_total_integrand (fun s => rho s * w s)) 0%:E) ->
  measure_almost_everywhere_on L1 J [set s | w s = 0].
Proof.
move=> [c hc] hreg.
pose u1 := fun z : X1 => w (prj z).
have hU1m := hsys_interval_one_measurable.
have hc1 := (hsys_project_integral_iff w c%:E).1 hc.
have hcU := (restricted_integral_zero_extension_iff hLeb1m _ _ hU1m).2 hc1.
have hloc : @locally_integrable R 1 hsys_interval_one u1.
  split.
    exact: (real_total_measurability_projection
      (measure_restrict_is_measure hLeb1m _) hcU.1).
  move=> K hK hKU.
  have hKm : measure_measurable Leb1 (K : set T1).
    apply: euclidean_distribution_measure_borel.
    exact: closed_borel_set (compact_closed (@metric_hausdorff R XT1) hK).
  have [b hb] := hsys_restricted_summable_subset hLeb1m hU1m hKm hKU hcU.
  by exists b.
have hae := gt_7_2_lone_regularisations_vanish hsys_interval_one_interior
  hloc _.
rewrite /measure_almost_everywhere_on euclidean_one_project_measure_preimage.
apply: hae => K hK hKU.
have [r [hr hV]] := gt_7_3_compact_interior_margin
  hsys_interval_one_interior hK hKU.
exists r; split=> // e he her x hx.
have [r' [her' hball]] := hV e her x hx.
have hJ (t : R) : `|t| <= e -> J (prj x + t).
  move=> ht.
  have := hball (x + emb t).
  rewrite /hsys_interval_one /= hsys_one_coordinate_add euclidean_one_embedK.
  apply; rewrite hsys_one_norm hsys_one_coordinate_sub hsys_one_coordinate_add.
  by rewrite euclidean_one_embedK addrAC subrr add0r; lra.
have /andP[ha0 _] : J (prj x + - e).
  by apply: hJ; rewrite normrN ger0_norm ?(ltW he).
have /andP[_ hb1] : J (prj x + e).
  by apply: hJ; rewrite ger0_norm ?(ltW he).
have hab : prj x + - e <= prj x + e by lra.
pose rho := fun s : R => psi1 e (x - emb s).
have hsupp s : ~ (prj x + - e <= s <= prj x + e) -> rho s = 0.
  move=> hs; apply/eqP; apply: contraT => /eqP hne.
  have := hsys_mollifier_support he hne; rewrite ltr_norml => /andP[h1 h2].
  by exfalso; apply: hs; apply/andP; split; lra.
have := hreg rho (prj x + - e) (prj x + e) (hsys_mollifier_class x he)
  ha0 hab hb1 hsupp.
move/hsys_project_integral_iff.
have -> : (fun z : X1 => rho (prj z) * w (prj z)) =
    (fun z => u1 z * psi1 e (x - z)).
  by apply: funext => z; rewrite /rho euclidean_one_projectK mulrC.
by [].
Qed.

End Regularise.
