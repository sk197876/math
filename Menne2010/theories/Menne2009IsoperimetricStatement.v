(** Menne (2009), “Some applications of the isoperimetric inequality for
    integral varifolds”, Adv. Calc. Var. 2, Theorem 2.2, Definition 2.3
    and Remark 2.4, pp. 255–256, and Menne (2010), Definition 3.3,
    p. 380.

    Theorem 2.2 states: suppose m ∈ N_0, n ∈ N, μ is a rectifiable n
    varifold in R^{n+m} with μ(R^{n+m}) < ∞ and ‖δμ‖(R^{n+m}) < ∞. Then
    for some positive, finite number γ depending only on n

        μ({x ∈ R^{n+m} : θ^n(μ, x) ≥ 1}) ≤ γ μ(R^{n+m})^{1/n} ‖δμ‖(R^{n+m}).

    Definition 2.3 lets γ_n denote the best constant γ in 2.2. Remark
    2.4: taking m = 0 and μ = L^n ⌞ B̄^n_1(0) yields γ_n ≥ ω_n^{-1/n}/n.
    Menne (2010), Definition 3.3, lets γ_n denote the smallest number
    with the property of 2.2 for every m ∈ N_0; it is the same number.

    The inequality for one codimension m and one constant γ is
    [menne_3_3_isoperimetric_property] of DensityLowerBoundStatement.v,
    with the representation of μ explained there. Since γ depends only on
    n, Theorem 2.2 is the existence, for each n ≥ 1, of one γ > 0 with
    this property in every codimension ([menne2009_2_2_statement]).
    Remark 2.4 is stated for every γ with the property in codimension 0
    ([menne2009_2_4_statement]); its proof uses only this codimension.

    The literal γ_n of Menne (2010), 3.3, is the infimum
    [menne_3_3_gamma] of the set of constants with the property in every
    codimension. [menne_3_3_gamma_of_statements] shows, from 2.2 and
    2.4, that this set is nonempty and bounded below, that its infimum is
    positive, that it has the property in every codimension, and that it
    is the least such constant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricDensities PartialFunctionUP MeasureUP EuclideanBallVolume ExtendedPositivePower RealPower.
From Allard Require Import AllardVarifolds AllardRectifiableVarifolds
  AllardFirstVariationFunctional.
From Menne2010 Require Import DensityLowerBoundStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Menne2009IsoperimetricStatement.
Variable R : realType.
Local Notation omega n := (euclidean_unit_ball_volume R n).

(** Source for [menne2009_2_2_statement]: Menne (2009), Theorem 2.2,
    p. 255: for n ∈ N there is a positive, finite γ, depending only on
    n, with μ({θ^n(μ, ·) ≥ 1}) ≤ γ μ(R^{n+m})^{1/n} ‖δμ‖(R^{n+m}) for
    every m ∈ N_0 and every rectifiable n varifold μ in R^{n+m} of finite
    mass and finite total first variation. Exact statement. *)
Definition menne2009_2_2_statement : Prop :=
  forall n : nat, (0 < n)%N ->
  exists gamma : R, 0 < gamma /\ forall m : nat, menne_3_3_isoperimetric_property n m gamma.

(** Source for [menne2009_2_4_statement]: Menne (2009), Remark 2.4,
    p. 256: taking m = 0 and μ = L^n ⌞ B̄^n_1(0) yields
    γ_n ≥ ω_n^{-1/n}/n. Stated for every γ with the property of 2.2 in
    codimension 0, which is what the example shows. Statement. *)
Definition menne2009_2_4_statement : Prop :=
  forall n : nat, (0 < n)%N -> forall gamma : R, menne_3_3_isoperimetric_property n 0 gamma ->
  real_power (omega n) (- n%:R^-1) / n%:R <= gamma.

(** Source for [menne_3_3_admissible]: Menne (2010), Definition 3.3,
    p. 380, and Menne (2009), Definition 2.3, p. 256: the numbers γ with
    the property of 2.2 for every m ∈ N_0. Definition. *)
Definition menne_3_3_admissible (n : nat) : set R :=
  [set gamma | forall m : nat, menne_3_3_isoperimetric_property n m gamma].

(** Source for [menne_3_3_gamma]: Menne (2010), Definition 3.3, p. 380:
    γ_n is the smallest number with the property of 3.3 for every
    m ∈ N_0; it is the infimum of [menne_3_3_admissible].
    [menne_3_3_gamma_of_statements] shows that the infimum is attained.
    Definition. *)
Definition menne_3_3_gamma (n : nat) : R := inf (menne_3_3_admissible n).

(** The lower bound of Remark 2.4 is positive. Supporting lemma. *)
Lemma menne2009_2_4_bound_gt0 (n : nat) :
  (0 < n)%N -> 0 < real_power (omega n) (- n%:R^-1) / n%:R.
Proof.
move=> n0; apply: divr_gt0; last by rewrite ltr0n.
exact: real_power_strictly_positive (euclidean_unit_ball_volumeE R n).2.
Qed.

(** If an extended real a satisfies a ≤ γ' k for every γ' in a set S of
    reals bounded below by b > 0, and 0 ≤ k < ∞, then a ≤ (inf S) k.
    Supporting lemma. *)
Local Lemma ereal_le_inf_mul (S : set R) (a : \bar R) (b k : R) :
  S !=set0 -> (forall g, S g -> b <= g) -> 0 < b -> 0 <= k ->
  (forall g, S g -> a <= (g * k)%:E)%E -> (a <= (inf S * k)%:E)%E.
Proof.
move=> [g0 Sg0] lower b0 k0 bound.
have has_inf_S : has_inf S by split; [exists g0 | exists b=> g /lower].
case: a bound=> [a bound | bound | _]; last by rewrite leNye.
- rewrite lee_fin; apply/ler_addgt0Pr=> eps eps0.
  have keps0 : 0 < eps / (k + 1) by rewrite divr_gt0 // ltr_wpDl.
  have [g Sg gS] := inf_adherent keps0 has_inf_S.
  have := bound g Sg; rewrite lee_fin=> /le_trans; apply.
  apply: le_trans (_ : (inf S + eps / (k + 1)) * k <= _).
    by rewrite ler_wpM2r // ltW.
  rewrite mulrDl lerD2l -mulrA ler_piMr ?ltW //.
  by rewrite mulrC ltr_pdivrMr ?ltr_wpDl // mul1r ltrDl.
- by have := bound g0 Sg0; rewrite leye_eq.
Qed.

(** Source for [menne_3_3_gamma_of_statements]: Menne (2010),
    Definition 3.3, p. 380, with Menne (2009), 2.2 and 2.4: the set of
    admissible constants is nonempty by 2.2 and bounded below by the
    positive number of 2.4. Its infimum γ_n is therefore a positive real
    number; it is admissible, since the inequality is preserved under
    γ ↓ γ_n, and hence it is the smallest admissible number. Supporting
    theorem (from the statements of 2.2 and 2.4). *)
Theorem menne_3_3_gamma_of_statements :
  menne2009_2_2_statement -> menne2009_2_4_statement ->
  forall n : nat, (0 < n)%N ->
  [/\ 0 < menne_3_3_gamma n,
    forall m : nat, menne_3_3_isoperimetric_property n m (menne_3_3_gamma n) &
    forall gamma : R, (forall m : nat, menne_3_3_isoperimetric_property n m gamma) ->
      menne_3_3_gamma n <= gamma].
Proof.
move=> h22 h24 n n0.
pose b := real_power (omega n) (- n%:R^-1) / n%:R.
have b0 : 0 < b := menne2009_2_4_bound_gt0 n0.
have [g0 [_ admissible_g0]] := h22 n n0.
have nonempty : menne_3_3_admissible n !=set0 by exists g0.
have lower g : menne_3_3_admissible n g -> b <= g by move=> adm; exact: h24 n n0 g (adm 0%N).
have has_lb : has_lbound (menne_3_3_admissible n) by exists b=> g /lower.
have b_le : b <= menne_3_3_gamma n.
  by apply: lb_le_inf=> // g /lower.
have least gamma : menne_3_3_admissible n gamma -> menne_3_3_gamma n <= gamma.
  by move=> adm; exact: (ge_inf has_lb adm).
split=> //; first exact: lt_le_trans b_le.
move=> m V mu variation rect mu_fin var_fin.
have is_V := rect.1.
have mu0 : (0 <= mu setT)%E := measure_nonnegative (allard_3_1 is_V).1 setT.
have var0 : (0 <= variation setT)%E by exact: total_first_variation_ge0.
have [x mux] : exists x : R, mu setT = x%:E.
  by move: mu0 mu_fin; case: (mu setT)=> // x _ _; exists x.
have [v varv] : exists v : R, variation setT = v%:E.
  by move: var0 var_fin; case: (variation setT)=> // v _ _; exists v.
have admissible g : menne_3_3_admissible n g ->
    (mu [set x | exists2 t, partial_function_graph (metric_density n mu) x t & (1 <= t)%E] <=
      (g * (real_power x n%:R^-1 * v))%:E)%E.
  move=> adm; have := adm m V rect mu_fin var_fin.
  by rewrite -/mu -/variation mux varv /= -!EFinM mulrA.
rewrite mux varv /= -!EFinM -mulrA.
apply: (ereal_le_inf_mul nonempty lower b0 _ admissible).
rewrite mulr_ge0 ?real_power_nonnegative //.
by rewrite -lee_fin -varv.
Qed.

End Menne2009IsoperimetricStatement.
