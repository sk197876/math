(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.10 (lem:structure): the map

      Υ(y) = Σ_{x ∈ A ∩ u^{-1}[{y}]} Q(x)
           = Σ_{x ∈ A ∩ u^{-1}[{y}]} |Du(x)|^n / |J u(x)| Y(Du(x)),

    the convex combination θ_0(y)^{-1} Υ(y) ∈ Ψ_κ for y ∈ M, and the
    H^n ⌞ M measurability of θ = θ_0|M and of X = (θ_0^{-1} Υ)|M, by
    (eq:structure:area) applied to the coordinates of Q with respect to a
    basis of Hom(R^{n+1}, R^{n+1}). The sums over the finite fibres are
    indexed by the finite sets [fset_set] of mathcomp; θ and X are total
    functions, and only their values on M matter. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis FiniteDualDimension InnerNorm InnerProductUP
  InnerMetric HomInner HilbertFormCompactness EuclideanLebesgueDimensions
  ExtendedRealOrderTopology InnerConvex PartialFunctionUP
  PartialFunctionBasic MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasurableTotalBasic MeasurableAlmostModification
  RestrictedFunctionMeasurability MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureUpperIntegralScale
  MeasureIntegralScaleLaw MeasureFiniteCharacteristicIntegral
  MeasureAbsoluteSummability PartialExtendedOrderLoci
  PartialAbsolutePartsGraph SummableRealFunctionUP
  MeasureStepIntegralIdentification
  MeasurableRealEmbedding RealTotalMeasurabilityProjection
  ExtendedLatticeDensity ScalarCountableEmbedding TotalScalarLpUP
  RealReciprocalBorel BorelFunctionUP BorelFunctionBasic
  FiniteCoordinateMeasurability NumericalSum NumericalSumFiniteSupport
  FibreNumericalIntegrand HausdorffMeasure MeasurableGraphEquivalence
  LipschitzUP NonnegativeSum BorelRegularMeasureUP.
From DPGPR Require Import DgprMainMeasure.
From GT2001 Require Import SobolevVectorMaps.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysDistortionSet HsysPushSetting HsysPushMeasure.
From Kolasinski2026 Require Import HsysStructureCutoff HsysStructureSets HsysStructureArea
  HsysStructureDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexCombination.
Variables (R : realType) (V : lmodType R) (C : set V).
Hypothesis hC : is_inner_convex C.

(** Source for [hsys_sum_pos]: a non-empty finite sum of positive reals
    is positive. *)
Lemma hsys_sum_pos (I : eqType) (s : seq I) (c : I -> R) :
  s != [::] -> (forall j, j \in s -> 0 < c j) -> 0 < \sum_(j <- s) c j.
Proof.
case: s => [//|j s] _ hc; rewrite big_cons.
apply: (lt_le_trans (hc j (mem_head _ _))); rewrite lerDl big_seq.
apply: sumr_ge0 => k hk; apply: ltW; apply: hc.
by rewrite in_cons hk orbT.
Qed.

(** Source for [hsys_convex_combination]: Kolasiński (2026), proof of
    3.10: "θ_0(y)^{-1} Υ(y) is a convex combination of elements of Ψ_κ,
    and belongs to Ψ_κ"; a convex set contains the convex combinations of
    its finite families (Federer 1.1.2 and 2.1.1; induction on the
    number of terms). *)
Lemma hsys_convex_combination (I : eqType) (s : seq I) (c : I -> R)
    (v : I -> V) :
  s != [::] -> (forall i, i \in s -> 0 < c i) ->
  (forall i, i \in s -> C (v i)) ->
  C ((\sum_(i <- s) c i)^-1 *: \sum_(i <- s) c i *: v i).
Proof.
elim: s => [//|i s ih] _ hc hv.
have hci : 0 < c i by apply: hc; rewrite mem_head.
have hvi : C (v i) by apply: hv; rewrite mem_head.
rewrite !big_cons.
case: (eqVneq s [::]) => [->|hs].
  by rewrite !big_nil addr0 addr0 scalerA mulVf ?scale1r // gt_eqF.
have hcs j : j \in s -> 0 < c j.
  by move=> hj; apply: hc; rewrite in_cons hj orbT.
have hvs j : j \in s -> C (v j).
  by move=> hj; apply: hv; rewrite in_cons hj orbT.
have hz := ih hs hcs hvs.
set a := c i; set b := \sum_(j <- s) c j; set S := \sum_(j <- s) c j *: v j.
have hb : 0 < b := hsys_sum_pos hs hcs.
have hab : 0 < a + b by rewrite addr_gt0.
pose t := b / (a + b).
have ht0 : 0 <= t by rewrite divr_ge0 // ltW.
have ht1 : t <= 1 by rewrite ler_pdivrMr // mul1r lerDr ltW.
have he : (a + b)^-1 *: (a *: v i + S) = (1 - t) *: v i + t *: (b^-1 *: S).
  rewrite scalerDr !scalerA; congr (_ *: _ + _ *: _).
    have hab0 : a + b != 0 by rewrite gt_eqF.
    rewrite /t -[X in X - _](mulfV hab0) -mulrBl.
    by rewrite addrK mulrC.
  by rewrite /t mulrAC mulfV ?mul1r // gt_eqF.
by rewrite he; exact: hC hvi hz t ht0 ht1.
Qed.

End ConvexCombination.

Section RealHelpers.
Variables (R : realType) (S : choiceType) (mu : set S -> \bar R).
Hypothesis hm : is_measure mu.

(** Source for [hsys_summable_scale]: Federer 2.4.4(5), p. 82: positive
    multiples of summable functions are summable. *)
Lemma hsys_summable_scale (c : R) (g : S -> R) : 0 < c ->
  summable_real_functions mu g -> summable_real_functions mu (fun x => c * g x).
Proof.
move=> hc [a ha]; exists (c * a).
have h := measure_integral_positive_scale hm hc ha.
rewrite -EFinM in h; apply: (measure_integral_graph_equivalent _ h) => x y.
exact: real_total_scale_embedding_graph.
Qed.

(** Source for [hsys_dominated_summable]: Federer 2.4.9, p. 85, last
    sentence of the proof: a μ measurable real function dominated by a
    μ summable function is μ summable ([dgpr_dominated_summable] of DPGPR
    for an arbitrary measure). *)
Lemma hsys_dominated_summable (f H : S -> R) :
  is_measure_measurable_function mu (real_total_integrand f) ->
  summable_real_functions mu H -> (forall x, `|f x| <= H x) ->
  summable_real_functions mu f.
Proof.
move=> hf hH hb.
have hdom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand f))
    (real_total_integrand H)).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)).
  move=> x _; exists (`|f x|)%:E, (H x)%:E; split.
    exists (f x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; exact: hb.
exact: (measure_dominated_summable hm hf hH hdom).1.
Qed.

(** Source for [hsys_real_borel_postcompose]: Federer 2.3.2(4), p. 73:
    the composition of a μ measurable real function with a Borel function
    is μ measurable. *)
Lemma hsys_real_borel_postcompose (g : S -> R) (k : R -> R) :
  is_borel_function (k : real_line_metric R -> real_line_metric R) ->
  is_measure_measurable_function mu (real_total_integrand g) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => k (g x))).
Proof.
move=> hk hg.
have h1 := real_total_measurability_projection hm hg.
have h2 := measurable_total_borel_postcomposition hm h1 hk.
have h3 := measurable_total_real_embedding hm h2.
apply: (measurable_function_graph_equivalent _ h3) => x z.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [hsys_extended_fine_measurable]: Federer 2.3.2: if
    θ_0 : S -> [0, ∞] is μ measurable, so is the real function
    fine ∘ θ_0. *)
Lemma hsys_extended_fine_measurable (k : S -> \bar R) :
  is_measure_measurable_function mu
    (partial_function_total (k : S -> extended_real_line R)) ->
  is_measure_measurable_function mu
    (real_total_integrand (fun x => fine (k x))).
Proof.
move=> hk; have h := fine_density_measurable hm hk.
exact: (@scalar_real_integrand_measurable R S mu hm _ h).
Qed.

End RealHelpers.

Section UpsilonDefinitions.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).

(** Source for [hsys_structure_Upsilon]: Kolasiński (2026), proof of 3.10,
    Υ(y) = Σ_{x ∈ A ∩ u^{-1}[{y}]} Q(x) for y ∈ M (where the fibre is
    finite); the sum is indexed by the finite set [fset_set] of the
    fibre. *)
Definition hsys_structure_Upsilon (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) (F : nat -> set X) (y : Z) : Hom Z Z :=
  \sum_(x <- fset_set (hsys_structure_A u Du R0 kappa rho F `&`
    [set x | u x = y])) hsys_structure_Q Du x.

(** Source for [hsys_structure_theta]: Kolasiński (2026), proof of 3.10,
    θ = θ_0|M, as a real function; θ_0 is finite on M. *)
Definition hsys_structure_theta (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) (F : nat -> set X) (y : Z) : R :=
  fine (hsys_structure_theta0 u Du R0 kappa rho F y).

(** Source for [hsys_structure_X]: Kolasiński (2026), proof of 3.10,
    X = (θ_0^{-1} Υ)|M. *)
Definition hsys_structure_X (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) (F : nat -> set X) (y : Z) : Hom Z Z :=
  (hsys_structure_theta u Du R0 kappa rho F y)^-1 *:
    hsys_structure_Upsilon u Du R0 kappa rho F y.

End UpsilonDefinitions.

Section StructureUpsilon.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HZZ := (real_norm_metric_space hNZZ).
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
Local Notation Q := (hsys_structure_Q Du).
Local Notation Ju x := (NZ (hsys_map_J Du x)).
Local Notation mu := (hsys_mu_measure hP).
Local Notation theta0 := (hsys_structure_theta0 u Du R0 kappa rho F).
Local Notation theta := (hsys_structure_theta u Du R0 kappa rho F).
Local Notation Ups := (hsys_structure_Upsilon u Du R0 kappa rho F).
Local Notation Xf := (hsys_structure_X u Du R0 kappa rho F).
Local Notation E0 := ([set y : NTZ | R0 < NZ y]).
Local Notation c0 := (Num.sqrt (n%:R : R) ^+ n).
Local Notation fibre y := (A `&` [set x | u x = y]).
Local Notation cutE psi := (fun x => if x \in A then (psi x)%:E else 0%E).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hLr : is_borel_regular_measure Leb := euclidean_lebesgue_borel_regular R n.
Let hHm : is_measure HN := @hausdorff_measure_is_measure R TZ n.

(** Source for [hsys_structure_theta_sum]: θ(y) is the finite sum
    Σ_{x ∈ A ∩ u^{-1}[{y}]} |Du(x)|^n / |J u(x)| when the fibre is
    finite. *)
Lemma hsys_structure_theta_sum y : finite_set (fibre y) ->
  theta y = \sum_(x <- fset_set (fibre y)) w x.
Proof.
by move=> hfin; rewrite /hsys_structure_theta hsys_structure_theta0_sum.
Qed.

(** Source for [hsys_structure_theta_ge]: Kolasiński (2026), 3.10,
    θ : M -> [n^{n/2}, ∞): θ_0(y) >= n^{n/2} on u[A]. *)
Lemma hsys_structure_theta_ge y : (u @` A) y -> (theta0 y < +oo)%E ->
  c0 <= theta y.
Proof.
move=> hy hfin; have h := hsys_structure_theta0_image hy.
have h0 : (0 <= theta0 y)%E := nonnegative_sum_nonnegative _ _.
rewrite /hsys_structure_theta -lee_fin fineK //.
by rewrite fin_num_abs gee0_abs.
Qed.

(** Source for [hsys_structure_Upsilon_Y]: Kolasiński (2026), proof of
    3.10, Υ(y) = Σ_{x ∈ A ∩ u^{-1}[{y}]} |Du(x)|^n / |J u(x)| Y(Du(x)),
    by 3.10, Q(x) = |Du(x)|^n / |J u(x)| Y(Du(x)) for x ∈ A. *)
Lemma hsys_structure_Upsilon_Y y : finite_set (fibre y) ->
  Ups y = \sum_(x <- fset_set (fibre y)) w x *: hsys_Y (Du x).
Proof.
move=> hfin; rewrite /hsys_structure_Upsilon; apply: eq_big_seq => x.
rewrite in_fset_set // => /set_mem [hA _].
exact: hsys_structure_Q_Y hn (hsys_structure_A_P hA).
Qed.

(** Source for [hsys_structure_X_Psi]: Kolasiński (2026), proof of 3.10:
    "Since A ⊆ P, Y(Du(x)) ∈ Ψ_κ for x ∈ A. Hence θ_0(y)^{-1} Υ(y) is a
    convex combination of elements of Ψ_κ, and belongs to Ψ_κ, for
    y ∈ M" (2.7, 2.8). *)
Lemma hsys_structure_X_Psi y : (u @` A) y -> finite_set (fibre y) ->
  hsys_Psi kappa (Xf y).
Proof.
move=> [x0 hA0 hx0] hfin.
rewrite /hsys_structure_X hsys_structure_theta_sum //.
rewrite hsys_structure_Upsilon_Y //.
apply: hsys_convex_combination; first exact: hsys_Psi_convex.
- apply/eqP => hs; have : x0 \in fset_set (fibre y).
    by rewrite in_fset_set // mem_set.
  rewrite -[x0 \in fset_set _]/(x0 \in (fset_set (fibre y) : seq X)).
  by rewrite hs.
- move=> x; rewrite in_fset_set // => /set_mem [hA _].
  exact: lt_le_trans (hsys_c0_gt0 R hn) (hsys_structure_weight_A hA).
- move=> x; rewrite in_fset_set // => /set_mem [hA _].
  have [_ _ hD hk] := hsys_structure_A_P hA.
  by apply: hsys_Y_Psi => //; rewrite exprn_gt0 // inner_norm_gt0.
Qed.

(** Source for [hsys_structure_fibre_sum_graph]: on a finite fibre, the
    numerical sum of Federer 2.1.1(4), p. 52, is the finite sum. *)
Lemma hsys_structure_fibre_sum_graph (psi : X -> R) y :
  finite_set (fibre y) ->
  partial_function_graph (fibre_numerical_integrand u (cutE psi)) y
    (\sum_(x <- fset_set (fibre y)) psi x)%:E.
Proof.
move=> hfin; apply/hsys_fibre_cut_numerical.
apply: numerical_sum_real_finite_support => x.
  by rewrite in_fset_set // => /set_mem.
by move=> hx; rewrite in_fset_set // mem_set.
Qed.

(** Source for [hsys_structure_fibre_sum_measurable]: Kolasiński (2026),
    proof of 3.10: by (eq:structure:area), the fibre sum is H^n
    measurable; on M it is the finite sum, hence the latter is
    H^n ⌞ M measurable (Federer 2.3.2 and 2.3.3). *)
Lemma hsys_structure_fibre_sum_measurable (psi : X -> R) (M : set TZ)
    (b : \bar R) :
  (forall y, M y -> finite_set (fibre y)) ->
  is_measure_integral HN (fibre_numerical_integrand u (cutE psi)) b ->
  is_measure_measurable_function (measure_restrict HN M)
    (real_total_integrand (fun y => \sum_(x <- fset_set (fibre y)) psi x)).
Proof.
move=> hfin hi.
have hr := @measurable_function_for_restricted_measure R _ _ HN hHm M _ hi.1.
apply: (measurable_function_almost_equal (measure_restrict_is_measure hHm M)
  hr).
rewrite /measure_almost_equal /measure_almost_everywhere /measure_restrict.
have -> : M `&` ~` partial_function_agreement
    (fibre_numerical_integrand u (cutE psi))
    (real_total_integrand (fun y => \sum_(x <- fset_set (fibre y)) psi x))
    = set0.
  apply/seteqP; split=> // y [hM hn0]; apply: hn0.
  exists (\sum_(x <- fset_set (fibre y)) psi x)%:E; split.
    exact: hsys_structure_fibre_sum_graph (hfin y hM).
  exact/real_total_integrand_graph.
exact: measure_empty hHm.
Qed.

End StructureUpsilon.
