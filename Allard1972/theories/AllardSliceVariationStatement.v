(** Allard (1972), 4.10(2), pp. 441–442; blueprint al:4.10(2)
    (sections2to5.tex). The file contains only the exact statement. The
    proof of 6.1 uses it as a hypothesis; track A4 proves it from 4.10(1)
    and 2.6(3).

    Representation, as in [AllardMonotonicityLemmaStatement]. A varifold V
    in an open set W is a Radon measure on pi^{-1}[W] ⊆ G_k(R^n); ‖V‖ and
    ‖δV‖ are measures over R^n; “‖δV‖ is a Radon measure on W” means that
    ‖δV‖ is finite on the compact subsets of W. The restriction
    V ⌞ {(x, S) : r < f(x)} is [measure_restrict] of V to the
    corresponding subset of pi^{-1}[W]. The support spt ‖V‖ is taken in W,
    that is W ∩ spt ‖V‖ with the support over R^n. A function f : W → R is
    a function on R^n of which only the values on W enter; its continuity
    on the open set W is continuity at each point of W. The neighbourhood
    on which f is smooth is an open set O ⊆ W; Df is the differential of f
    on O and grad f is given by Df(x)(v) = v • grad f(x) for x ∈ O
    (Federer 3.1.1). The integrals over r are upper integrals with respect
    to L^1 over the open interval {r : a < r < b}; the first integral on
    the right is the upper integral over π^{-1}[B ∩ {x : a < f(x) < b}],
    as the blueprint says. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealMetricBackground MetricSubsetBackground NormDifferentialUP NormRegularity
  DifferentialGradientUP RealNormUP TopologicalBorel ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP MeasureUP MeasureAlmostUP
  MeasureRestriction MeasureSupport MeasureIntegralBounds MeasureSubsetIntegral
  LebesgueScalarMeasure HilbertFormCompactness.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSliceVariationStatement.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation S := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).

(** Source for [allard_superlevel_varifold]: Allard 4.10, p. 441:
    V ⌞ {(x, S) : r < f(x)} for a varifold V in an open set W.
    Definition. *)
Definition allard_superlevel_varifold (W : set X)
    (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R) (f : X -> R) (r : R) :=
  measure_restrict V [set z : @metric_subset R GB (pi @^-1` W) | r < f (set_val z).1].

(** Source for [allard_4_10_2_statement]: Allard blueprint al:4.10(2)
    (Allard 4.10(2), pp. 441–442): suppose W is an open subset of R^n,
    V ∈ V_k(W), ‖δV‖ is a Radon measure on W, −∞ < a < b < ∞, f : W → R is
    continuous and f is smooth on a neighbourhood of
    spt ‖V‖ ∩ {x : a ≤ f(x) ≤ b}. Then for L^1 almost all r with
    a < r < b, ‖δ(V ⌞ {(x, S) : r < f(x)})‖ is a Radon measure on W, and
    ∫_a^b ‖δ(V ⌞ {(x, S) : r < f(x)})‖(B) dL^1 r
      ≤ ∫^*_{(B ∩ {x : a < f(x) < b}) × G(n, k)} |S(grad f(x))| dV(x, S)
        + ∫_a^b ‖δV‖(B ∩ {x : r < f(x)}) dL^1 r
    whenever B is a Borel subset of W. Exact statement. *)
Definition allard_4_10_2_statement : Prop :=
  forall (W : set X) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R)
      (a b : R) (f : X -> R^o) (O : set X) (Df : X -> Hom E R^o) (gradf : X -> E),
    open W -> @allard_local_varifold R n k W V ->
    let ambient := @allard_local_to_ambient R n k W V in
    let variation := @allard_local_total_first_variation R n k W V in
    (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
    a < b ->
    (forall x, W x -> {for x, continuous (f : X -> S)}) ->
    open O -> O `<=` W ->
    W `&` measure_support (varifold_weight ambient) `&` [set x | a <= f x <= b] `<=` O ->
    norm_class_all_orders hN hS O f ->
    (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
    (forall x, O x -> is_differential_gradient (@euclidean_inner_product R n) (Df x) (gradf x)) ->
    let slice_variation r :=
      @allard_local_total_first_variation R n k W (allard_superlevel_varifold V f r) in
    measure_almost_everywhere_on lambda `]a, b[
      [set r | forall C : set X, compact C -> C `<=` W -> (slice_variation r C < +oo)%E] /\
    forall B : set X, borel_set B -> B `<=` W ->
      (measure_subset_upper_integral lambda `]a, b[
          (partial_function_total (fun r : S => (slice_variation r B : extended_real_line R)))
        <= measure_subset_upper_integral ambient (pi @^-1` (B `&` [set x | (a < f x < b)%R]))
            (real_total_integrand (fun z : GB => N ((set_val z.2 : Hom E E) (gradf z.1))))
          + measure_subset_upper_integral lambda `]a, b[
            (partial_function_total (fun r : S =>
              (variation (B `&` [set x | (r < f x)%R]) : extended_real_line R))))%E.

End AllardSliceVariationStatement.
