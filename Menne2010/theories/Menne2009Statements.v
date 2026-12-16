(** Menne (2009), “Some applications of the isoperimetric inequality for
    integral varifolds”, Adv. Calc. Var. 2, 2.5, p. 256 (Menne 2010
    cites it as [11, 2.5]). Suppose n, m, p = 1, U = B_r(a) for some
    a ∈ R^{n+m} and 0 < r < ∞, and μ are as in 2.1, a ∈ spt μ,
    0 < ε < γ_n^{-1}, and

        ‖δμ‖(B̄_ρ(a)) ≤ ε μ(B̄_ρ(a))^{1−1/n}  whenever 0 < ρ < r;

    then μ(B̄_ρ(a)) ≥ ((γ_n^{-1} − ε)/n)^n ρ^n whenever 0 < ρ < r.

    In 2.1 (p. 255) with p = 1, m ∈ N_0, n ∈ N, and μ is a rectifiable
    n varifold in U of locally bounded first variation with θ^n(μ, x) ≥ 1
    for μ almost all x ∈ U. The second assertion of 2.5 (“Also note, …”)
    is not stated here.

    The number γ_n of Menne (2009), Definition 2.3, is the best constant
    in the isoperimetric inequality 2.2; it is the number γ_n of Menne
    (2010), Definition 3.3. As in DensityLowerBoundStatement.v, the
    statement is made for every γ > 0 satisfying the inequality of 3.3 in
    the codimension m in question, with γ in place of γ_n. For γ ≥ γ_n the
    hypothesis ε < γ^{-1} is stronger and the conclusion weaker than
    Menne's, so the parametrised statement is implied by 2.5, and γ = γ_n
    is an instance once γ_n is known to be finite. The representation of
    μ is that of DensityLowerBoundStatement.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MetricDensities PartialFunctionUP MeasureUP MeasureAlmostUP
  MeasureSupport ExtendedPositivePower MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements DensityLowerBoundStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Menne2009Statements.
Variable R : realType.
Local Notation P n m := (@euclidean_inner_productP R (n + m)).
Local Notation X n m := (inner_metric_space (P n m)).
Local Notation L n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation Ball := (@metric_closed_ball R _).

(** Source for [menne2009_2_5_statement]: Menne (2009), 2.5, p. 256,
    for p = 1 and a constant γ > 0 with the property of Menne (2010), 3.3,
    in codimension m in place of γ_n. Statement (exact up to this
    parametrisation). *)
Definition menne2009_2_5_statement : Prop :=
  forall (m n : nat) (gamma epsilon : R),
    (0 < n)%N -> 0 < gamma -> menne_3_3_isoperimetric_property n m gamma ->
    0 < epsilon < gamma^-1 ->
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
        epsilon%:E * extended_positive_power (mu (Ball a rho)) (1 - n%:R^-1))%E) ->
    forall rho, 0 < rho < r ->
      ((((gamma^-1 - epsilon) / n%:R) ^+ n * rho ^+ n)%:E <= mu (Ball a rho))%E.

End Menne2009Statements.
