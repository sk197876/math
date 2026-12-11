(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.10 (lem:structure): the density

      θ_0(y) = Σ_{x ∈ A ∩ u^{-1}[{y}]} |Du(x)|^n / |J u(x)|,

    the bound θ_0(y) >= n^{n/2} card(A ∩ u^{-1}[{y}]), the H^n
    measurability of θ_0 and of u[A], the estimate

      n^{n/2} H^n(u[A]) <= ∫ θ_0 dH^n = μ_ρ(R^{n+1} ∖ B(0, R_0)) < ∞,

    and the Borel set M ⊆ u[A] with H^n(u[A] ∖ M) = 0 and θ_0 < ∞ on M
    (Federer 2.2.3, p. 61, and 2.10.2(1), p. 171). The sum is the sum
    of Federer 2.1.1(3), p. 52. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  finmap classical_sets cardinality reals constructive_ereal ereal topology
  order_topology lra.
From mathcomp.analysis.normedtype_theory Require Import num_normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HomInner HilbertFormCompactness
  EuclideanLebesgueDimensions ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasurableFunctionUP MeasurableFunctionBorel MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP BorelRegularMeasureUP
  BorelRegularSandwich TopologicalBorel HausdorffMeasure
  HausdorffClosedCoverAgreement LipschitzUP NonnegativeSum
  NonnegativeSumConstant NonnegativeSumExtendedScale CountingMeasure
  FibreNonnegativeSum NonnegativeIntegralSetBound CountableOrderIntervals
  BorelFunctionUP BorelFunctionBasic.
From GT2001 Require Import SobolevVectorMaps.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting HsysDaniellRadonUP HsysDaniellRadon HsysPushMeasure.
From Kolasinski2026 Require Import HsysStructureCutoff HsysStructureSets
  HsysStructureArea HsysStructureReduce.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section InfiniteLevel.
Variables (R : realType) (S : choiceType).

(** Source for [hsys_infinite_level_null]: Federer 2.4.5, p. 84, and
    2.4.3: a non-negative function with finite integral is finite almost
    everywhere, since c μ{g = ∞} <= ∫ g dμ for every c > 0. *)
Lemma hsys_infinite_level_null (mu : set S -> \bar R) (g : S -> \bar R)
    (a : R) :
  is_measure mu -> (forall x, 0 <= g x)%E ->
  is_measure_integral mu (partial_function_total g) a%:E ->
  mu [set x | g x = +oo%E] = 0%E.
Proof.
move=> hm hg ha.
have hb (c : R) : 0 < c -> (c%:E * mu [set x | g x = +oo%E] <= a%:E)%E.
  move=> hc.
  have hA x : [set x | g x = +oo%E] x -> (c%:E <= g x)%E.
    by move=> /= ->; rewrite leey.
  exact: (@nonnegative_integral_arbitrary_set_bound R S mu hm g _ c a%:E
    hg hc hA ha).
have h0 := measure_nonnegative hm [set x | g x = +oo%E].
case hs : (mu [set x | g x = +oo%E]) h0 => [s| |] h0.
- rewrite lee_fin in h0; apply/eqP; rewrite eqe; apply/negPn/negP => hs0.
  have hsp : 0 < s by rewrite lt_neqAle eq_sym hs0.
  have h1 := hb 1 ltr01; rewrite hs mul1e lee_fin in h1.
  have hc : 0 < (a + 1) / s by apply: divr_gt0 => //; lra.
  have := hb _ hc; rewrite hs -EFinM lee_fin mulfVK ?gt_eqF //; lra.
- by have := hb 1 ltr01; rewrite hs mul1e leye_eq.
- by move: h0; rewrite leeNy_eq.
Qed.

End InfiniteLevel.

Section ThetaDefinition.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).

(** Source for [hsys_structure_theta0]: Kolasiński (2026), proof of 3.10,
    θ_0(y) = Σ_{x ∈ A ∩ u^{-1}[{y}]} |Du(x)|^n / |J u(x)| for
    y ∈ R^{n+1}, the sum of Federer 2.1.1(3), p. 52. *)
Definition hsys_structure_theta0 (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) (F : nat -> set X) (y : Z) : \bar R :=
  nonnegative_sum (hsys_structure_A u Du R0 kappa rho F `&` [set x | u x = y])
    (fun x => (hsys_structure_weight Du x)%:E).

End ThetaDefinition.

Section StructureDensity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation HN := (@hausdorff_measure R TZ n).
Local Notation RL := (real_line_metric R).

Variables (u : X -> Z) (Du : X -> Hom X Z) (R0 kappa rho : R).
Variables (f : X -> Z) (Df : X -> Hom X Z) (F : nat -> set T).
Hypothesis hP : hsys_push_hypotheses u Du rho.
Hypothesis hn : (2 <= n)%N.
Hypothesis hrho : 0 < rho < 1.
Hypothesis hdist : measure_almost_everywhere_on Leb
  (hsys_ball 0 1 `&` [set x | R0 < NZ (u x)])
  [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)].
Hypothesis hu : is_borel_function (u : T -> TZ).
Hypothesis hDu : is_borel_function (Du : T -> HXZ).
Hypothesis hf : is_vector_sobolev_map (@hsys_whole_interior R n) n%:R f Df.
Hypothesis hfu : forall x, hsys_ball 0 rho x -> f x = u x /\ Df x = Du x.
Hypothesis hFc : forall i, closed (F i).
Hypothesis hFm : forall i, F i `<=` F i.+1.
Hypothesis hFN : Leb (~` \bigcup_i F i) = 0%E.
Hypothesis hFL : forall i, is_metric_lipschitz (F i) (f : T -> TZ).

Local Notation P := (hsys_structure_P u Du R0 kappa rho).
Local Notation A := (hsys_structure_A u Du R0 kappa rho F).
Local Notation w := (hsys_structure_weight Du).
Local Notation Ju x := (NZ (hsys_map_J Du x)).
Local Notation mu := (hsys_mu_measure hP).
Local Notation theta0 := (hsys_structure_theta0 u Du R0 kappa rho F).
Local Notation E0 := ([set y : NTZ | R0 < NZ y]).
Local Notation c0 := (Num.sqrt (n%:R : R) ^+ n).
Local Notation fibre y := (A `&` [set x | u x = y]).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hLr : is_borel_regular_measure Leb := euclidean_lebesgue_borel_regular R n.
Let hHm : is_measure HN := @hausdorff_measure_is_measure R TZ n.
Let hHr : is_borel_regular_measure HN :=
  @hausdorff_measure_borel_regular R TZ n.
Let hmu : is_measure mu := hsys_daniell_radon_is_measure (hsys_mu_daniell hP).

(** Source for [hsys_c0_gt0]: n^{n/2} > 0. *)
Lemma hsys_c0_gt0 : 0 < c0.
Proof. by rewrite exprn_gt0 // sqrtr_gt0 ltr0n; case: n hn. Qed.

(** Source for [hsys_structure_weight_A]: |Du(x)|^n / |J u(x)| >= n^{n/2}
    > 0 for x ∈ A (2.5(1)). *)
Lemma hsys_structure_weight_A x : A x -> c0 <= w x.
Proof.
by move=> hA; exact: hsys_structure_weight_ge (hsys_structure_A_P hA).
Qed.

(** Source for [hsys_structure_theta0_card]: Kolasiński (2026), proof of
    3.10: "θ_0(y) >= n^{n/2} card(A ∩ u^{-1}[{y}])", the cardinal being
    the counting measure of Federer 2.1.2, p. 54. *)
Lemma hsys_structure_theta0_card y :
  (c0%:E * counting_measure (fibre y) <= theta0 y)%E.
Proof.
rewrite counting_measure_sum.
have he := @nonnegative_sum_extended_scale R _ (fibre y) (fun _ => 1%:E) c0%:E.
rewrite -he; last 2 first.
- by rewrite lee_fin (ltW hsys_c0_gt0).
- by move=> *; rewrite lee_fin.
apply: nonnegative_sum_mono => x [hA _].
by rewrite mule1 lee_fin; exact: hsys_structure_weight_A.
Qed.

(** Source for [hsys_structure_theta0_image]: θ_0(y) >= n^{n/2} for
    y ∈ u[A]. *)
Lemma hsys_structure_theta0_image y : (u @` A) y -> (c0%:E <= theta0 y)%E.
Proof.
move=> [x hA hxy]; apply: le_trans (nonnegative_sum_term _ (conj hA hxy)).
by rewrite lee_fin; exact: hsys_structure_weight_A.
Qed.

(** Source for [hsys_structure_theta0_out]: Kolasiński (2026), proof of
    3.10: "θ_0 = 0 outside u[A]". *)
Lemma hsys_structure_theta0_out y : ~ (u @` A) y -> theta0 y = 0%E.
Proof.
move=> hy; apply: nonnegative_sum_zero => x [hA hxy].
by exfalso; apply: hy; exists x.
Qed.

(** Source for [hsys_structure_image_E0]: u[A] ⊆ R^{n+1} ∖ B(0, R_0),
    since |u(x)| > R_0 for x ∈ P. *)
Lemma hsys_structure_image_E0 : u @` A `<=` E0.
Proof. by move=> y [x hA <-]; have [_ hux _ _] := hsys_structure_A_P hA. Qed.

(** Source for [hsys_structure_E0_borel]: R^{n+1} ∖ B(0, R_0) is open,
    hence Borel (Federer 2.2.1, p. 59). *)
Lemma hsys_structure_E0_borel : borel_set E0.
Proof.
apply: open_borel_set.
have hc := @real_norm_metric_norm_continuous R _ _ hNZ.
exact: (open_comp (fun y _ => hc y) (@open_gt R R0)).
Qed.

(** Source for [hsys_structure_theta0_integral]: Kolasiński (2026), proof
    of 3.10: by (eq:structure:area) with ψ = |Du|^n |J u|^{-1} and by
    (eq:structure:A) with E = R^{n+1} ∖ B(0, R_0), θ_0 is H^n measurable
    and ∫ θ_0 dH^n = μ_ρ(R^{n+1} ∖ B(0, R_0)). *)
Theorem hsys_structure_theta0_integral :
  is_measure_integral HN (partial_function_total theta0) (mu E0).
Proof.
have hw0 x : A x -> 0 <= w x.
  by move=> hA; exact: le_trans (ltW hsys_c0_gt0) (hsys_structure_weight_A hA).
have hm : is_measure_measurable_function Leb
    (real_total_integrand (hsys_structure_cut A w)).
  apply: hsys_real_borel_measurable hLm hLr _.
  exact: hsys_structure_cut_borel
    (hsys_structure_A_borel R0 kappa rho hu hDu hFc)
    (hsys_structure_weight_borel hDu).
have [a [hL hH]] := hsys_structure_area_nonnegative hf hfu hFc hFm hFN hFL
  hw0 hm.
have hE := hsys_structure_A_mu hP hn hrho hdist hFN hsys_structure_E0_borel
  (fun y (h : E0 y) => h).
have he : (fun x => hsys_structure_cut A w x * Ju x) =
    hsys_structure_cut (A `&` ((u : T -> NTZ) @^-1` E0))
      (fun x => hsys_hom_norm (Du x) ^+ n).
  apply: funext => x; rewrite /hsys_structure_cut.
  case: (pselect (A x)) => hA; last by rewrite !memNset ?mul0r //; case.
  have hPx := hsys_structure_A_P hA; have [_ hux _ _] := hPx.
  rewrite !mem_set //; rewrite /hsys_structure_weight mulfVK //.
  by rewrite gt_eqF // (hsys_structure_P_jacobian hPx).
rewrite he in hL; rewrite -(measure_integral_unique hL hE).
have -> : theta0 = fibre_nonnegative_sum u
    (fun x => if x \in A then (w x)%:E else 0%E).
  by apply: funext => y; rewrite hsys_fibre_cut_nonnegative.
exact: hH.
Qed.

(** Source for [hsys_structure_mu_E0_finite]: μ_ρ is a finite measure
    (3.4). *)
Lemma hsys_structure_mu_E0_finite : exists a : R, mu E0 = a%:E.
Proof.
have h0 := measure_nonnegative hmu E0.
have h1 : (mu E0 < +oo)%E.
  exact: le_lt_trans (measure_mono hmu (subsetT E0))
    (hsys_mu_measure_finite hP).
exists (fine (mu E0)); rewrite fineK //.
by rewrite fin_num_abs gee0_abs.
Qed.

(** Source for [hsys_structure_image_measurable]: Kolasiński (2026), proof
    of 3.10: "Hence u[A] = {y : θ_0(y) > 0} is H^n measurable"
    (Federer 2.3.2(1), p. 73). *)
Lemma hsys_structure_image_measurable : measure_measurable HN (u @` A).
Proof.
have he : u @` A = theta0 @^-1` [set t : extended_real_line R | (0 < t)%E].
  apply/seteqP; split=> y /=.
    by move=> hy; apply: lt_le_trans (hsys_structure_theta0_image hy);
      rewrite lte_fin hsys_c0_gt0.
  move=> hy; apply: contrapT => hn0.
  by move: hy; rewrite hsys_structure_theta0_out // ltxx.
rewrite he -partial_function_total_preimage.
apply: (measurable_function_borel_preimage hHm
  hsys_structure_theta0_integral.1).
by apply: open_borel_set; exact: order_strict_upper_ray_open.
Qed.

(** Source for [hsys_structure_image_bound]: Kolasiński (2026), proof of
    3.10: n^{n/2} H^n(u[A]) <= ∫ θ_0 dH^n = μ_ρ(R^{n+1} ∖ B(0, R_0)) < ∞
    (Federer 2.4.5, p. 84). *)
Lemma hsys_structure_image_bound :
  (c0%:E * HN (u @` A) <= mu E0)%E /\ (HN (u @` A) < +oo)%E.
Proof.
have hb : (c0%:E * HN (u @` A) <= mu E0)%E.
  apply: (@nonnegative_integral_arbitrary_set_bound R _ HN hHm theta0 _ c0
    _ _ hsys_c0_gt0 _ hsys_structure_theta0_integral).
    by move=> y; exact: nonnegative_sum_nonnegative.
  exact: hsys_structure_theta0_image.
split=> //.
have [a ha] := hsys_structure_mu_E0_finite.
rewrite ha in hb; have h0 := measure_nonnegative hHm (u @` A).
case hs : (HN (u @` A)) h0 hb => [s| |] h0 hb.
- by rewrite ltry.
- by rewrite gt0_muley ?lte_fin ?hsys_c0_gt0 // leye_eq in hb.
- by move: h0; rewrite leeNy_eq.
Qed.

(** Source for [hsys_structure_theta0_finite_ae]: θ_0 < ∞ H^n almost
    everywhere, since ∫ θ_0 dH^n < ∞ (Federer 2.4.5, p. 84). *)
Lemma hsys_structure_theta0_finite_ae : HN [set y | theta0 y = +oo%E] = 0%E.
Proof.
have [a ha] := hsys_structure_mu_E0_finite.
have hi := hsys_structure_theta0_integral; rewrite ha in hi.
apply: hsys_infinite_level_null hHm _ hi => y.
exact: nonnegative_sum_nonnegative.
Qed.

(** Source for [hsys_structure_fibre_finite]: Kolasiński (2026), proof of
    3.10: "If y ∈ M, the set A ∩ u^{-1}[{y}] is finite", since
    n^{n/2} card(A ∩ u^{-1}[{y}]) <= θ_0(y) < ∞. *)
Lemma hsys_structure_fibre_finite y :
  (theta0 y < +oo)%E -> finite_set (fibre y).
Proof.
move=> hy; apply: contrapT => hinf.
have hc := hsys_structure_theta0_card y.
rewrite counting_measure_sum
  (@nonnegative_sum_infinite_constant R _ _ 1 ltr01 hinf)
  in hc.
rewrite gt0_muley ?lte_fin ?hsys_c0_gt0 // leye_eq in hc.
by rewrite (eqP hc) ltxx in hy.
Qed.

(** Source for [hsys_structure_theta0_sum]: θ_0(y) is the finite sum
    Σ_{x ∈ A ∩ u^{-1}[{y}]} |Du(x)|^n / |J u(x)| when the fibre is finite
    (Federer 2.1.1(3), p. 52). *)
Lemma hsys_structure_theta0_sum y : finite_set (fibre y) ->
  theta0 y = (\sum_(x <- fset_set (fibre y)) w x)%:E.
Proof.
move=> hfin; rewrite /hsys_structure_theta0 -[in LHS](fset_setK hfin).
rewrite nonnegative_sum_finite; first by rewrite sumEFin.
move=> x; rewrite in_fset_set // => /set_mem [hA _].
rewrite lee_fin.
exact: le_trans (ltW hsys_c0_gt0) (hsys_structure_weight_A hA).
Qed.

(** Source for [hsys_structure_M]: Kolasiński (2026), proof of 3.10:
    "Since H^n is Borel regular [Federer 2.10.2(1)], there is by [2.2.3] a
    Borel set M ⊆ u[A] with H^n(u[A] ∖ M) = 0 and θ_0(y) < ∞ for
    y ∈ M"; H^n{θ_0 = ∞} = 0 since ∫ θ_0 dH^n < ∞. *)
Theorem hsys_structure_M : exists M : set TZ, [/\ borel_set M, M `<=` u @` A,
  (forall y, M y -> theta0 y < +oo)%E & HN ((u @` A) `\` M) = 0%E].
Proof.
pose S := u @` A `&` [set y | (theta0 y < +oo)%E].
have hS : measure_measurable HN S.
  have h1 := hsys_structure_image_measurable.
  rewrite /S; apply: (@measure_measurable_intersection R _ HN hHm _ _ h1).
  have he : [set y | (theta0 y < +oo)%E] = partial_function_preimage
      (partial_function_total theta0)
      [set t : extended_real_line R | (t < +oo)%E].
    by rewrite partial_function_total_preimage.
  rewrite he; apply: (measurable_function_borel_preimage hHm
    hsys_structure_theta0_integral.1).
  by apply: open_borel_set; exact: order_strict_lower_ray_open.
have hSf : (HN S < +oo)%E.
  exact: le_lt_trans (measure_mono hHm (@subIsetl _ _ _))
    hsys_structure_image_bound.2.
have [D [B [hD [hB [hDS [hSB hBD]]]]]] :=
  borel_regular_finite_sandwich hHm hHr hS hSf.
exists D; split=> //; try by move=> y /hDS [].
apply: (measure_null_subset hHm _
  (measure_null_union hHm hBD hsys_structure_theta0_finite_ae)).
move=> y [hy hDy]; case: (eqVneq (theta0 y) +oo%E) => hyo; first by right.
by left; split=> //; apply: hSB; split=> //=; rewrite ltey.
Qed.

End StructureDensity.
