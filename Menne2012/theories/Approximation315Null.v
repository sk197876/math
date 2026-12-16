(** Menne (2010), proof of Lemma 3.15(1)(2), p. 392: the sets Z and N and
    L^n(N) = 0.

    The paper defines Y (Approximation315Function.v, [menne_3_15_Y]), Z
    as the set of z ∈ B̄_r(π(a)) with Σ_{x ∈ A(z)} θ^n(μ, x) ≤ Q − 1 and
    θ^n(μ, x) ∈ N_0 for x ∈ A(z) ([menne_3_15_Z]), and
    N = B̄_r(π(a)) ∖ (Y ∪ Z) ([menne_3_15_N]); a = 0 and r = 1 in the
    paper. Clearly Y ∩ Z = ∅ ([menne_3_15_YZ_disjoint]). The paper then
    states: “by the concluding remark of the preceding paragraph
    L^n(N) = 0 because θ^n(μ, x) ∈ N_0 for H^n almost all x ∈ U”
    ([menne_3_15_N_null]). The concluding remark is the counting
    assertion Σ_{x ∈ A(y)} θ^n(μ, x) ≤ Q whenever θ^n(μ, x) ∈ N_0 for
    x ∈ A(y) ([menne_3_15_counting]); it enters as a hypothesis, as in
    Approximation315Function.v. A sum of numbers in N_0 which is at
    most Q is a natural number ([menne_fibre_sum_natural]); hence
    N ⊆ π(S) with S = {x ∈ A : θ^n(μ, x) ∉ N_0} ([menne_3_15_N_bad]).

    The “H^n almost all” is supplied as follows. By Allard 3.5(1)(c)
    ([allard_local_3_5_1_c]) μ(S) = 0. Since θ^n(μ, x) = 0 wherever
    θ^{*n}(μ, x) = 0, the upper density is positive on S. On the parts
    of U with compact closure in U, μ agrees with the weight of a
    varifold in R^{n+m}, a Radon measure, so Federer 2.10.19(3) in the
    form [subgraph_core_positive_density_hausdorff_null] gives
    H^n(S) = 0 ([menne_local_positive_density_hausdorff_null]). The map
    π has Lipschitz constant 1, so H^n(π(S)) = 0 by Federer 2.10.11
    ([null_hausdorff_lipschitz_image]), and L^n(π(S)) = 0 by Federer
    2.10.35 ([euclidean_hausdorff_spherical_lebesgue]).

    The first assertion of 3.15(5), L^n(Y̅ ∖ Y) = 0, follows from
    L^n(N) = 0 once Y̅ ∩ Z = ∅ ([menne_3_15_5_closure_N],
    [menne_3_15_5_leb]); that inclusion (p. 396, by Lemma 3.11) is
    still a hypothesis.

    “Y and Z are L^n measurable” ([menne_3_15_YZ_measurable]): Y and Z
    are the full and short fibre sets of Menne (2012), proof of 5.7(1),
    and are universally measurable by Menne (2012), 5.2(2) and 5.5
    ([menne_good_fibre_density_measurable]).

    Divergences: the statements are those of the paper. The set A is any
    subset of the open set U (any Borel subset for the measurability).
    Proof route: the paper derives the measurability of Y and Z from
    Federer 3.2.22(3); here it is derived as in Menne (2012), proof of
    5.7(1), p. 30, for the same sets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  cardinality reals constructive_ereal topology.
From mathcomp Require Import lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction RadonMeasureUP MetricDensities PartialFunctionUP
  MetricDensityNumericalBounds NonnegativeSum NonnegativeSumSupport NonnegativeSumRestriction HausdorffMeasure
  LipschitzUP NullLipschitzArea EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  SubgraphCorePositiveDensityNull AdmissibleDeformationRectifiableLocal CompleteMetricUP
  TopologicalBorel EuclideanLebesgueBoxes EuclideanMetricCompleteness EuclideanMetricSeparability
  NormMetricScaleContinuity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalVarifoldOpenRestriction AllardLocalIntegralDensity
  AllardLocalWeightRegularity.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement ProjectionPairGeometry Approximation315Function
  UniversalMeasurability NaturalFibreMultiplicity GoodFibreMeasurability
  FibreDensityMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalPositiveDensityNull.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation L U := (@metric_subset R GB (@grassmann_bundle_point R n k @^-1` U)).

(** Source for [menne_local_positive_density_hausdorff_null]: Federer
    2.10.19(3), p. 181, used in Menne (2010), proof of Lemma 3.15(1)(2),
    p. 392, for the weight μ of a varifold in an open set U: a μ null
    subset S of U with θ^{*k}(μ, x) > 0 for x ∈ S satisfies H^k(S) = 0.
    Supporting lemma. *)
Lemma menne_local_positive_density_hausdorff_null (U S : set X) (V : set (L U) -> \bar R) :
  open U -> @allard_local_varifold R n k U V -> S `<=` U -> local_varifold_weight V S = 0%E ->
  (forall x, S x -> (0 < upper_metric_density k (local_varifold_weight V) x)%E) ->
  @hausdorff_measure R X k S = 0%E.
Proof.
move=> open_U is_V S_U null_S pos_S.
have measure_mu := local_varifold_weight_is_measure is_V.
have [K [O [K_prop O_prop _ cover]]] := open_set_compact_exhaustion open_U.
have measure_H := @hausdorff_measure_is_measure R X k.
have split_S : S `<=` \bigcup_j (S `&` O j).
  by move=> x Sx; have [j _ Oj] := cover x (S_U x Sx); exists j.
apply: (measure_null_subset measure_H split_S).
apply: (measure_null_countable_union measure_H (countableP [set: nat]))=> j _.
have [compact_K K_U] := K_prop j; have [open_O O_K] := O_prop j.
have [measure_j radon_j] := allard_3_1 (allard_local_base_cut_varifold is_V compact_K K_U).
have agree A : A `<=` O j ->
    varifold_weight (allard_local_base_cut V (K j)) A = local_varifold_weight V A.
  by move=> sub_A; apply: local_varifold_weight_base_cut; exact: subset_trans sub_A O_K.
apply: (subgraph_core_positive_density_hausdorff_null measure_j radon_j).
  rewrite agree; last by move=> x [].
  by apply: (measure_null_subset measure_mu _ null_S)=> x [].
move=> x [Sx Ox].
have same : measure_restrict (varifold_weight (allard_local_base_cut V (K j))) (O j) =
    measure_restrict (local_varifold_weight V) (O j).
  by apply: funext=> A; rewrite /measure_restrict agree //; exact: subIsetl.
have [upper_j _] := metric_density_open_restrict k
  (varifold_weight (allard_local_base_cut V (K j))) open_O Ox.
have [upper_mu _] := metric_density_open_restrict k (local_varifold_weight V) open_O Ox.
by rewrite -upper_j same upper_mu; exact: pos_S.
Qed.

End LocalPositiveDensityNull.

Section ApproximationNull.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation Xn := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm P).
Local Notation Nn := (inner_norm (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (@grassmann_bundle_point R (n + m) n @^-1` W)).

Variables (T : G) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Variables (U : set X) (V : set (L U) -> \bar R) (A : set X) (Q : nat).
Local Notation mu := (local_varifold_weight V).
Local Notation upper := (upper_metric_density n mu).
Local Notation fibre y := (menne2012_fibre pi A y).
Local Notation Y := (menne_3_15_Y mu pi A Q).

(** Source for [menne_3_15_Z]: Menne (2010), proof of Lemma 3.15(1)(2),
    p. 392: Z is the set of z ∈ B̄_r(π(a)) with
    Σ_{x ∈ A(z)} θ^n(μ, x) ≤ Q − 1 and θ^n(μ, x) ∈ N_0 for x ∈ A(z)
    (a = 0, r = 1 in the paper). Definition. *)
Definition menne_3_15_Z (a : X) (r : R) : set Xn :=
  [set y | metric_closed_ball (pi a : Xn) r y /\
    (nonnegative_sum (fibre y) upper <= (Q%:R - 1)%:E)%E /\
    forall x, fibre y x -> menne2012_natural_density mu x].

(** Source for [menne_3_15_N]: Menne (2010), proof of Lemma 3.15(1)(2),
    p. 392: N = B̄_r(π(a)) ∖ (Y ∪ Z). Definition. *)
Definition menne_3_15_N (a : X) (r : R) : set Xn :=
  metric_closed_ball (pi a : Xn) r `\` (Y a r `|` menne_3_15_Z a r).

(** Source for [menne_3_15_YZ_disjoint]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: “Clearly, Y ∩ Z = ∅.” Direct formalisation. *)
Lemma menne_3_15_YZ_disjoint (a : X) (r : R) : Y a r `&` menne_3_15_Z a r = set0.
Proof.
apply/seteqP; split=> // y [[_ [sum_y _]] [_ [le_y _]]].
by move: le_y; rewrite sum_y lee_fin; lra.
Qed.

(** Source for [menne_fibre_sum_natural]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: if θ^n(μ, x) ∈ N_0 for x ∈ A(y) and
    Σ_{x ∈ A(y)} θ^n(μ, x) ≤ Q, the sum is a natural number. Supporting
    lemma. *)
Lemma menne_fibre_sum_natural (y : Xn) :
  (forall x, fibre y x -> menne2012_natural_density mu x) ->
  (nonnegative_sum (fibre y) upper <= (Q%:R)%:E)%E ->
  exists j : nat, nonnegative_sum (fibre y) upper = (j%:R)%:E.
Proof.
move=> nat_y sum_le.
pose Pos := menne_3_15_positive_fibre mu pi A y.
have theta_y x : fibre y x -> upper x = ((menne_3_15_theta mu x)%:R)%:E.
  by move=> hx; exact: (menne_3_15_theta_natural (nat_y x hx)).1.
have theta1 x : Pos x -> (1 <= menne_3_15_theta mu x)%N.
  by move=> [hx pos]; move: pos; rewrite theta_y // lte_fin ltr0n.
have finite_P : finite_set Pos.
  apply: contrapT=> /(infinite_set_fset Q.+1) [F sub_F card_F].
  have : ((#|` F|)%:R%:E <= nonnegative_sum (fibre y) upper)%E.
    apply: le_trans (nonnegative_sum_upper _ (fun x hx => (sub_F x hx).1)).
    rewrite -sum1_size natr_sum -sumEFin !big_seq; apply: lee_sum=> x hx.
    by rewrite theta_y ?lee_fin ?ler_nat; [exact: theta1 (sub_F x hx)|exact: (sub_F x hx).1].
  move=> /le_trans /(_ sum_le); rewrite lee_fin ler_nat leqNgt=> /negP; apply.
  exact: leq_trans card_F.
have pos0 x : fibre y x -> (0 <= upper x)%E by move=> hx; rewrite theta_y // lee_fin ler0n.
exists (\sum_(x <- fset_set Pos) menne_3_15_theta mu x)%N.
rewrite (nonnegative_sum_split Pos pos0).
rewrite (@nonnegative_sum_zero _ _ (fibre y `\` _)) ?adde0; last first.
  move=> x [hx not_pos]; apply/eqP; rewrite eq_le pos0 // andbT leNgt; apply/negP=> pos.
  exact: not_pos.
have -> : fibre y `&` Pos = Pos.
  by apply/seteqP; split=> [x [] | x hx] //; split=> //; exact: hx.1.
rewrite -[X in nonnegative_sum X _](fset_setK finite_P) nonnegative_sum_finite; last first.
  by move=> x; rewrite in_fset_set // => /set_mem [hx _]; exact: pos0.
rewrite big_seq (eq_bigr (fun x => ((menne_3_15_theta mu x)%:R)%:E)); last first.
  by move=> x; rewrite in_fset_set // => /set_mem [hx _]; exact: theta_y.
by rewrite -big_seq sumEFin -natr_sum.
Qed.

(** Source for [menne_3_15_N_bad]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392, “by the concluding remark of the preceding
    paragraph”: for y ∈ N some x ∈ A(y) has θ^n(μ, x) ∉ N_0. The
    concluding remark (the counting assertion, [menne_3_15_counting]) is
    a hypothesis. Proof step. *)
Lemma menne_3_15_N_bad (s : R) (a : X) (r : R) (y : Xn) :
  0 <= s ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 ->
      N ((set_val T : Hom E E) (x2 - x1)) <= s * N (x2 - x1)) ->
    (nonnegative_sum Xs upper <= (Q%:R)%:E)%E) ->
  menne_3_15_N a r y -> exists2 x, fibre y x & ~ menne2012_natural_density mu x.
Proof.
move=> s0 counting [base_y not_YZ]; apply: contrapT=> all_nat.
have nat_y x : fibre y x -> menne2012_natural_density mu x.
  by move=> hx; apply: contrapT=> not_nat; apply: all_nat; exists x.
have flat x1 x2 : fibre y x1 -> fibre y x2 ->
    N ((set_val T : Hom E E) (x2 - x1)) <= s * N (x2 - x1).
  move=> [_ pi1] [_ pi2]; have [-> _ _] := menne_projection_norms projections (x2 - x1).
  have -> : pi (x2 - x1) = 0 by rewrite linearB /= pi1 pi2 subrr.
  by rewrite inner_norm0 mulr_ge0 // inner_norm_nonnegative.
have sum_le := counting (fibre y) (fun x hx => hx.1) nat_y flat.
have [j sum_j] := menne_fibre_sum_natural nat_y sum_le.
have : (j <= Q)%N by move: sum_le; rewrite sum_j lee_fin ler_nat.
rewrite leq_eqVlt=> /orP [/eqP jQ | jQ]; apply: not_YZ; [left | right]; split=> //.
  by rewrite sum_j jQ.
by split=> //; rewrite sum_j lee_fin lerBrDr natr1 ler_nat.
Qed.

(** Source for [menne_3_15_N_null]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: “L^n(N) = 0 because θ^n(μ, x) ∈ N_0 for H^n
    almost all x ∈ U.” Direct formalisation, with the counting assertion
    as a hypothesis. *)
Theorem menne_3_15_N_null (s : R) (a : X) (r : R) :
  open U -> is_local_integral_varifold V -> A `<=` U -> 0 <= s ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 ->
      N ((set_val T : Hom E E) (x2 - x1)) <= s * N (x2 - x1)) ->
    (nonnegative_sum Xs upper <= (Q%:R)%:E)%E) ->
  @euclidean_lebesgue_measure R n (menne_3_15_N a r) = 0%E.
Proof.
move=> open_U integral_V A_U s0 counting.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
pose S := [set x | A x /\ ~ menne2012_natural_density mu x].
have N_S : menne_3_15_N a r `<=` (fun x : X => pi x : Xn) @` S.
  move=> y Ny; have [x [Ax pi_x] not_nat] := menne_3_15_N_bad s0 counting Ny.
  by exists x.
have null_S : mu S = 0%E.
  apply: (measure_null_subset measure_mu _ (allard_local_3_5_1_c open_U integral_V)).
  by move=> x [_ not_nat] [q [_ at_q]]; apply: not_nat; exists q.
have pos_S x : S x -> (0 < upper x)%E.
  move=> [_ not_nat]; have [lower0 upper0] := metric_densities_nonnegative n x measure_mu.
  rewrite lt_def upper0 andbT; apply/eqP=> upper_x; apply: not_nat; exists 0%N.
  have -> : ((0%N)%:R : R)%:E = 0%E by [].
  apply/metric_density_graph; split=> //; apply/eqP; rewrite eq_le lower0 andbT -upper_x.
  exact: metric_densities_ordered.
have S_U : S `<=` U by move=> x [Ax _]; exact: A_U.
have H_S := menne_local_positive_density_hausdorff_null open_U integral_V.1 S_U null_S pos_S.
have lip : is_metric_lipschitz_bound setT (fun x : X => pi x : Xn) 1.
  split=> [|u v _ _]; first exact: ler01.
  rewrite !inner_metric_distanceE mul1r -linearB.
  exact: (menne_projection_contract projections (u - v)).1.
have H_pi := null_hausdorff_lipschitz_image lip H_S.
apply: (measure_null_subset (@euclidean_lebesgue_is_measure R n) N_S).
by rewrite -(euclidean_hausdorff_spherical_lebesgue _).1.
Qed.

(** Source for [menne_3_15_5_closure_N]: Menne (2010), proof of Lemma
    3.15(5), p. 395: with the first inclusion Y̅ ⊆ N ∪ Y, that is
    Y̅ ∩ Z = ∅, one has Y̅ ∖ Y ⊆ N. Proof step. *)
Lemma menne_3_15_5_closure_N (a : X) (r : R) :
  (forall y, closure (Y a r) y -> ~ menne_3_15_Z a r y) ->
  closure (Y a r) `\` Y a r `<=` menne_3_15_N a r.
Proof.
move=> not_Z y [cl_y not_Y]; split; last by move=> /= [Yy|Zy]; [exact: not_Y|exact: not_Z cl_y Zy].
have Y_base : Y a r `<=` metric_closed_ball (pi a : Xn) r by move=> z [].
have := closureS Y_base cl_y.
by rewrite -(closure_id _).1 //; exact: metric_closed_ball_closed.
Qed.

(** Source for [menne_3_15_5_leb]: Menne (2010), Lemma 3.15(5), p. 390,
    first assertion, with its proof, p. 395: L^n(Y̅ ∖ Y) = 0, from
    L^n(N) = 0 and the inclusion Y̅ ⊆ N ∪ Y (a hypothesis here, see the
    handoff). Proof step. *)
Lemma menne_3_15_5_leb (s : R) (a : X) (r : R) :
  open U -> is_local_integral_varifold V -> A `<=` U -> 0 <= s ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 ->
      N ((set_val T : Hom E E) (x2 - x1)) <= s * N (x2 - x1)) ->
    (nonnegative_sum Xs upper <= (Q%:R)%:E)%E) ->
  (forall y, closure (Y a r) y -> ~ menne_3_15_Z a r y) ->
  @euclidean_lebesgue_measure R n (closure (Y a r) `\` Y a r) = 0%E.
Proof.
move=> open_U integral_V A_U s0 counting not_Z.
apply: (measure_null_subset (@euclidean_lebesgue_is_measure R n)
  (menne_3_15_5_closure_N not_Z)).
exact: menne_3_15_N_null open_U integral_V A_U s0 counting.
Qed.

Local Notation pm := (fun z : X => (pi z : Xn)).
Local Notation locus := (@menne_natural_density_locus R X mu n).
Local Notation value := (@menne_natural_density_value R X mu n).

(** Source for [menne_3_15_fibre_sum_value]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: if θ^n(μ, x) ∈ N_0 for x ∈ A(y), then
    Σ_{x ∈ A(y)} θ^n(μ, x) is the sum of the natural density values of
    Menne (2012), 5.5. Supporting lemma. *)
Lemma menne_3_15_fibre_sum_value (y : Xn) :
  (forall x, fibre y x -> menne2012_natural_density mu x) ->
  nonnegative_sum (fibre y) upper = @menne_natural_fibre_sum R X Xn pm A value y.
Proof.
move=> natural; apply: nonnegative_sum_ext=> x fx.
have [j graph_j] := natural x fx.
by rewrite (menne_natural_density_valueE graph_j) graph_j.1.
Qed.

(** Source for [menne_3_15_natural_locus]: θ^n(μ, x) ∈ N_0 if and only if
    x lies in the natural density locus of Menne (2012), 5.5. Supporting
    lemma. *)
Lemma menne_3_15_natural_locus (x : X) : menne2012_natural_density mu x <-> locus x.
Proof. by split=> [[j graph_j] | [j _ graph_j]]; exists j. Qed.

(** Source for [menne_3_15_YE]: Y is the full fibre set of Menne (2012),
    proof of 5.7(1), p. 30, over B̄_r(π(a)). Supporting lemma. *)
Lemma menne_3_15_YE (a : X) (r : R) :
  Y a r = @menne_full_fibre_set R X Xn pm A locus value (metric_closed_ball (pi a : Xn) r) Q.
Proof.
apply/seteqP; split=> y [ball_y].
  move=> [sum natural]; split=> //; split.
    by move=> x /natural /menne_3_15_natural_locus.
  by rewrite -menne_3_15_fibre_sum_value.
move=> [all_natural sum].
have natural x : fibre y x -> menne2012_natural_density mu x.
  by move=> fx; apply/menne_3_15_natural_locus; exact: all_natural.
by split=> //; split=> //; rewrite menne_3_15_fibre_sum_value.
Qed.

(** Source for [menne_3_15_ZE]: Z is the short fibre set of Menne (2012),
    proof of 5.7(1), p. 30, over B̄_r(π(a)). Supporting lemma. *)
Lemma menne_3_15_ZE (a : X) (r : R) : (0 < Q)%N ->
  menne_3_15_Z a r =
    @menne_short_fibre_set R X Xn pm A locus value (metric_closed_ball (pi a : Xn) r) Q.
Proof.
move=> Q_pos; have QE : (Q.-1%:R : R) = Q%:R - 1 by rewrite -subn1 natrB.
apply/seteqP; split=> y [ball_y].
  move=> [sum natural]; split=> //; split.
    by move=> x /natural /menne_3_15_natural_locus.
  by rewrite -menne_3_15_fibre_sum_value // QE.
move=> [all_natural sum].
have natural x : fibre y x -> menne2012_natural_density mu x.
  by move=> fx; apply/menne_3_15_natural_locus; exact: all_natural.
by split=> //; split=> //; rewrite menne_3_15_fibre_sum_value // -QE.
Qed.

(** Source for [menne_3_15_YZ_measurable]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: “Y and Z are L^n measurable.” The paper refers
    to Federer 3.2.22(3); the proof here follows Menne (2012), proof of
    5.7(1), p. 30, for the same sets: by 5.2(2) and 5.5 they are
    universally measurable ([menne_good_fibre_density_measurable]), hence
    L^n measurable. Direct formalisation, with this change of route. *)
Theorem menne_3_15_YZ_measurable (a : X) (r : R) :
  (0 < Q)%N -> open U -> is_local_integral_varifold V -> (mu U < +oo)%E -> borel_set A ->
  measure_measurable (@euclidean_lebesgue_measure R n) (Y a r) /\
  measure_measurable (@euclidean_lebesgue_measure R n) (menne_3_15_Z a r).
Proof.
move=> Q_pos open_U integral_V finite_U borel_A.
have derivation := allard_local_weight_derivation_measure open_U integral_V.1 finite_U.
have continuous_pm : continuous pm.
  apply: (@metric_fixed_lipschitz_continuous R X Xn _ 1 ler01)=> u v.
  rewrite !inner_metric_distanceE mul1r.
  have -> : pi u - pi v = pi (u - v) by rewrite linearB.
  exact: (menne_projection_contract projections (u - v)).1.
have [hY hZ] := @menne_good_fibre_density_measurable R X mu n Xn pm A
  (metric_closed_ball (pi a : Xn) r) Q derivation
  (@euclidean_metric_complete R (n + m)) (@euclidean_metric_separable R (n + m))
  (@metric_hausdorff R Xn) continuous_pm borel_A
  (closed_borel_set (@metric_closed_ball_closed R _ _ _)).
have leb S : menne_universally_measurable R S ->
    measure_measurable (@euclidean_lebesgue_measure R n) S.
  move=> hS; apply: hS (@euclidean_lebesgue_is_measure R n) _=> D closed_D.
  exact: euclidean_borel_measurable (closed_borel_set closed_D).
by rewrite menne_3_15_YE (menne_3_15_ZE _ _ Q_pos); split; apply: leb.
Qed.

End ApproximationNull.
