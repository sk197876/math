(** Allard (1972), blueprint lemma new:mono (sections6to8.tex), restating
    5.1(3), pp. 445–446, for points which need not lie in the support.
    The file contains only the exact statement. Track A51 proves it from
    5.1(1), 5.1(3) and 4.3; the proofs of 6.1–6.4 use it as a hypothesis.

    Representation. A varifold V in an open set W of R^n is a Radon measure
    on the subspace G_k(W) of G_k(R^n) ([allard_local_varifold]). Its weight
    ‖V‖ is the weight of its image in G_k(R^n), a measure over R^n which
    vanishes off W, and ‖δV‖ is [allard_local_total_first_variation], also
    a measure over R^n. The statement “‖δV‖ is a Radon measure on W” is
    expressed by the finiteness of ‖δV‖ on the compact subsets of W; the
    Borel regularity is part of the construction. The density
    Θ^k(‖V‖, y) of 2.8(2) is Federer's [metric_density] over R^n; for y ∈ W
    it depends only on the balls B(y, r) with small r, which lie in W. The
    quantities ‖V‖ B(y, r) with B(y, r) ⊆ W are finite and are used through
    [fine]. The standing hypothesis 1 ≤ k of Allard's section 6 is
    included. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  MetricSubsetBackground EuclideanBallVolume MetricDensities PartialFunctionUP
  RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardMonotonicityLemmaStatement.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation alpha := (euclidean_unit_ball_volume R k).

(** Source for [allard_new_mono_statement]: Allard blueprint, lemma new:mono
    (sections6to8.tex, l. 26): if W is open, V ∈ V_k(W), ‖δV‖ is a Radon
    measure on W, y ∈ W, 0 < R < ∞, B(y, R) ⊆ W, 0 ≤ Λ < ∞ and
    ‖δV‖ B(y, r) ≤ Λ ‖V‖ B(y, r) for 0 < r < R, then
    [r ↦ r^{-k} ‖V‖ B(y, r) exp(Λ r)] is nondecreasing on {r : 0 < r < R},
    Θ^k(‖V‖, y) ∈ R, and
    α(k) Θ^k(‖V‖, y) ≤ r^{-k} ‖V‖ B(y, r) exp(Λ r)
      ≤ R^{-k} ‖V‖ B(y, R) exp(Λ R) for 0 < r ≤ R.
    The radius R of the blueprint is [Rad]. Exact statement. *)
Definition allard_new_mono_statement : Prop :=
  forall (W : set X) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R)
      (y : X) (Rad Lambda : R),
    (1 <= k)%N -> open W -> @allard_local_varifold R n k W V ->
    let mu := varifold_weight (@allard_local_to_ambient R n k W V) in
    let variation := @allard_local_total_first_variation R n k W V in
    (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
    W y -> 0 < Rad -> Ball y Rad `<=` W -> 0 <= Lambda ->
    (forall r, 0 < r -> r < Rad ->
      (variation (Ball y r) <= Lambda%:E * mu (Ball y r))%E) ->
    let phi r := (r ^+ k)^-1 * fine (mu (Ball y r)) * exp (Lambda * r) in
    (forall r s, 0 < r -> r <= s -> s < Rad -> phi r <= phi s) /\
    exists c : R, partial_function_graph (metric_density k mu) y c%:E /\
      forall r, 0 < r -> r <= Rad -> alpha * c <= phi r /\ phi r <= phi Rad.

End AllardMonotonicityLemmaStatement.
