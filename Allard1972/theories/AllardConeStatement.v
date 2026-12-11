(** Allard (1972), 5.4, p. 450; blueprint al:5.4 (sections2to5.tex).
    The file contains only the exact statement [allard_5_4_statement];
    another track proves it. The setting of section 5 is that of the
    blueprint: U is an open subset of R^n, M = U and k ≥ 1.

    Representation, as in [AllardCompactnessStatement] and
    [AllardSliceVariationStatement]. A varifold V in the open set U is a
    Radon measure on G_k(U) = π^{-1}[U] ⊆ G_k(R^n), formalised as a measure
    on the metric subspace of G_k(R^n) over U ([allard_local_varifold]).
    Its weight ‖V‖ is the weight over R^n of the ambient image
    ([allard_local_to_ambient]), and its total first variation ‖δV‖ is
    [allard_local_total_first_variation]; “‖δV‖ is a Radon measure on U”
    means that ‖δV‖ is finite on the compact subsets of U. The limit
    lim_{i → ∞} V_i = V is taken in the weak topology of 2.6(2)
    ([allard_weak_space]). The lower limits are [limn_einf] in the
    extended reals. The densities are Federer's densities of 2.10.19 over
    R^n ([metric_density], [lower_metric_density]); for x ∈ U they agree
    with the densities over U, since small balls about x lie in U.

    The set {x : Θ^k(‖V_i‖, x) < d} is read as the set of points at which
    the density exists and is less than d. By 5.1(4) the density of
    ‖V_i‖ exists at ‖V_i‖ almost all points of U, so this reading changes
    the set only by a ‖V_i‖ null set. As in blueprint rem:5.4, the
    conclusion concerns the lower density Θ_*^k(‖V‖, x), which is what
    the proof gives; Allard writes the density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureAlmostUP PartialFunctionUP MetricDensities
  RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardLocalVarifolds AllardLocalFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardConeStatement.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight U V := (varifold_weight (@allard_local_to_ambient R n k U V)).
Local Notation variation U V := (@allard_local_total_first_variation R n k U V).

(** Source for [allard_5_4_statement]: Allard 5.4, p. 450; blueprint
    al:5.4: suppose 0 < d < ∞, V, V_1, V_2, … ∈ V_k(U),
    lim_{i → ∞} V_i = V, ‖δV_i‖ is a Radon measure on U for each i, W is
    an open subset of U, liminf_{i → ∞} ‖δV_i‖(W) < ∞ and
    liminf_{i → ∞} ‖V_i‖(W ∩ {x : Θ^k(‖V_i‖, x) < d}) = 0. Then
    Θ_*^k(‖V‖, x) ≥ d for ‖V‖ almost all x ∈ W. The sequence is indexed
    from 0. Exact statement. *)
Definition allard_5_4_statement : Prop :=
  forall (U : set X) (d : R) (V : set (L U) -> \bar R) (V_ : nat -> set (L U) -> \bar R)
      (W : set X),
    (0 < k)%N -> open U -> 0 < d ->
    @allard_local_varifold R n k U V -> (forall i, @allard_local_varifold R n k U (V_ i)) ->
    (V_ : nat -> allard_weak_space R (L U)) @ \oo --> (V : allard_weak_space R (L U)) ->
    (forall i (C : set X), compact C -> C `<=` U -> (variation U (V_ i) C < +oo)%E) ->
    open W -> W `<=` U ->
    (limn_einf (fun i => variation U (V_ i) W) < +oo)%E ->
    limn_einf (fun i => weight U (V_ i) (W `&` [set x | exists t : \bar R,
      partial_function_graph (metric_density k (weight U (V_ i))) x t /\ (t < d%:E)%E])) = 0%E ->
    measure_almost_everywhere_on (weight U V) W
      [set x | (d%:E <= lower_metric_density k (weight U V) x)%E].

End AllardConeStatement.
