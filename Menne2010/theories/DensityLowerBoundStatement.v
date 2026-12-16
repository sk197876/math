(** Menne (2010), Definition 3.3 and Lemma 3.4, p. 380. Definition 3.3
    lets γ_n denote the smallest number with the following property: if
    m ∈ N_0 and μ is a rectifiable n varifold in R^{n+m} with
    μ(R^{n+m}) < ∞ and ‖δμ‖(R^{n+m}) < ∞, then

        μ({x ∈ R^{n+m} : θ^n(μ, x) ≥ 1}) ≤ γ_n μ(R^{n+m})^{1/n} ‖δμ‖(R^{n+m}).

    Lemma 3.4 states: suppose m ∈ N_0, n ∈ N and δ > 0. Then there
    exists a positive number ε with the following property. If
    a ∈ R^{n+m}, 0 < r < ∞, μ is a rectifiable n varifold in B_r(a) of
    locally bounded first variation such that θ^n(μ, x) ≥ 1 for μ almost
    all x ∈ B_r(a), a ∈ spt μ, and

        ‖δμ‖(B̄_ρ(a)) ≤ (2γ_n)^{-1} μ(B̄_ρ(a))^{1−1/n}  for 0 < ρ < r,
        ‖δμ‖(B_r(a)) ≤ ε μ(B_r(a))^{1−1/n},

    then μ(B_r(a)) ≥ (1 − δ) ω_n r^n.

    The finiteness of γ_n is not settled in this development. The file
    therefore records the defining inequality of 3.3 for one codimension m
    and one constant γ ([menne_3_3_isoperimetric_property]), and states
    Lemma 3.4 for every γ > 0 with this property in the codimension in
    question, with (2γ)^{-1} in place of (2γ_n)^{-1}. Menne's lemma is the
    instance γ = γ_n once γ_n is known to be finite: γ_n is then the least
    such constant and it is positive by Menne (2009), Remark 2.4. A
    larger γ weakens the hypothesis on ‖δμ‖, so the parametrised
    statement is implied by Menne's.

    Representation, as in MultilayerStatements.v. A rectifiable n
    varifold in an open set W of R^{n+m} is a varifold V in W in the sense
    of [is_local_rectifiable_varifold] (Allard 3.5 with M = W and positive
    real weights). Its weight is [local_varifold_weight], its total first
    variation [allard_local_total_first_variation], and locally bounded
    first variation is [menne_locally_bounded_variation]. A rectifiable
    varifold in R^{n+m} is [is_rectifiable_varifold] with weight
    [varifold_weight] and total first variation [total_first_variation].
    The density θ^n(μ, x) is the partial function [metric_density]; the
    assertion θ^n(μ, x) ≥ 1 includes its existence. The power
    μ(R^{n+m})^{1/n} is [extended_positive_power]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MetricDensities PartialFunctionUP MeasureUP MeasureAlmostUP
  MeasureSupport HausdorffMeasure RectifiableSetUP NonnegativeSum EuclideanBallVolume
  ExtendedPositivePower MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardRectifiableVarifolds AllardFirstVariationFunctional AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalRectifiableVarifolds.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HK := (@hausdorff_measure R X k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).

(** Source for [is_local_rectifiable_varifold]: Allard 3.5, p. 431,
    with M = U: V ∈ RV_k(U) if V ∈ V_k(U) and there are positive numbers
    c_1, c_2, … and H^k measurable sets E_1, E_2, … ⊆ U with E_i ∩ K
    (H^k, k) rectifiable for every compact K ⊆ U, such that
    V(A) = Σ_i c_i v(E_i)(A) for A ⊆ G_k(U). As in
    [is_local_integral_varifold], v(E_i)(A) is the value of
    [set_varifold] on the image of A in G_k(R^n). Definition. *)
Definition is_local_rectifiable_varifold (U : set X) (V : set (L U) -> \bar R) : Prop :=
  @allard_local_varifold R n k U V /\
  exists (c : nat -> R) (E : nat -> set X),
    [/\ forall i, 0 < c i, forall i, E i `<=` U,
      forall i, measure_measurable HK (E i),
      forall i (K : set X), compact K -> K `<=` U -> is_measure_m_rectifiable HK k (E i `&` K) &
      forall A : set (L U), V A = nonnegative_sum [set: nat]
        (fun i => ((c i)%:E * @set_varifold R n k (E i) (set_val @` A))%E)].

(** Source for [local_integral_varifold_rectifiable]: Allard 3.5,
    p. 431, with M = U: IV_k(U) ⊆ RV_k(U), since positive integers are
    positive numbers. Supporting lemma. *)
Lemma local_integral_varifold_rectifiable (U : set X) (V : set (L U) -> \bar R) :
  @is_local_integral_varifold R n k U V -> is_local_rectifiable_varifold V.
Proof.
move=> [is_V [c [E [c_pos E_U measurable_E rectifiable_E decomposition]]]].
split=> //; exists (fun i => (c i)%:R), E; split=> //.
by move=> i; rewrite ltr0n.
Qed.

End LocalRectifiableVarifolds.

Section DensityLowerBoundStatement.
Variable R : realType.
Local Notation E n m := (R_n R (n + m)).
Local Notation P n m := (@euclidean_inner_productP R (n + m)).
Local Notation X n m := (inner_metric_space (P n m)).
Local Notation GB n m := (grassmann_bundle R (n + m) n).
Local Notation L n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation omega n := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R _).

(** Source for [menne_3_3_isoperimetric_property]: Menne (2010),
    Definition 3.3, p. 380: the inequality
    μ({x : θ^n(μ, x) ≥ 1}) ≤ γ μ(R^{n+m})^{1/n} ‖δμ‖(R^{n+m}) for every
    rectifiable n varifold μ in R^{n+m} with μ(R^{n+m}) < ∞ and
    ‖δμ‖(R^{n+m}) < ∞, for the codimension m. The number γ_n of 3.3 is
    the smallest γ with this property for every m ∈ N_0. Definition of
    the defining property. *)
Definition menne_3_3_isoperimetric_property (n m : nat) (gamma : R) : Prop :=
  forall V : set (GB n m) -> \bar R,
    let mu := varifold_weight V in
    let variation := @total_first_variation R (n + m) n V in
    @is_rectifiable_varifold R (n + m) n V ->
    (mu setT < +oo)%E -> (variation setT < +oo)%E ->
    (mu [set x | exists2 t, partial_function_graph (metric_density n mu) x t & (1 <= t)%E] <=
      gamma%:E * extended_positive_power (mu setT) n%:R^-1 * variation setT)%E.

(** Source for [menne_3_4_statement]: Menne (2010), Lemma 3.4, p. 380,
    for a constant γ > 0 with the property of 3.3 in codimension m in
    place of γ_n. Statement (exact up to this parametrisation). *)
Definition menne_3_4_statement : Prop :=
  forall (m n : nat) (gamma delta : R),
    (0 < n)%N -> 0 < gamma -> menne_3_3_isoperimetric_property n m gamma -> 0 < delta ->
  exists epsilon : R, 0 < epsilon /\
  forall (a : X n m) (r : R) (V : set (L n m (metric_open_ball a r)) -> \bar R),
    let W := metric_open_ball a r in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n W V in
    0 < r -> is_local_rectifiable_varifold V -> menne_locally_bounded_variation V ->
    measure_almost_everywhere_on mu W
      [set x | exists2 t, partial_function_graph (metric_density n mu) x t & (1 <= t)%E] ->
    measure_support mu a ->
    (forall rho, 0 < rho < r ->
      (variation (Ball a rho) <=
        ((2 * gamma)^-1)%:E * extended_positive_power (mu (Ball a rho)) (1 - n%:R^-1))%E) ->
    (variation W <= epsilon%:E * extended_positive_power (mu W) (1 - n%:R^-1))%E ->
    (((1 - delta) * omega n * r ^+ n)%:E <= mu W)%E.

End DensityLowerBoundStatement.
