(** Allard (1972), 7.1, p. 460; blueprint al:7.1 (sections6to8.tex,
    l. 776). The file contains only the exact statement of the
    isoperimetric inequality. It is proved by another track; Menne (2010)
    3.3 and Menne (2009) 2.2 use it as a hypothesis.

    Representation. As in [allard_new_mono_statement], a varifold V in an
    open set W of R^n is a Radon measure on the subspace G_k(W) of
    G_k(R^n) ([allard_local_varifold]). Its weight ‖V‖ is the weight of its
    image in G_k(R^n), a measure over R^n vanishing off W, and ‖δV‖ is
    [allard_local_total_first_variation]. The statement “‖δV‖ is a Radon
    measure on W” is the finiteness of ‖δV‖ on the compact subsets of W.
    The upper density Θ^{*k} is Federer's [upper_metric_density] over R^n.
    A function φ ∈ D(W, R) is a function of class ∞ on W whose support
    W ∩ Clos {x : φ(x) ≠ 0} is compact, with differential Dφ
    ([is_scalar_test_function]); the gradient is any map grad φ with
    Dφ(x)(w) = grad φ(x) • w, the defining property of the glossary.
    Integrals of nonnegative functions are the values of the measures
    with density of Federer 2.4.10: ∫_A f dμ = (μ ⌞ f)(A).

    The constant is c_1 = β(n) e k^{-1} α(k)^{-1/k}, where β(n) is the
    positive integer of 2.7(1). The statement is asserted for every
    positive integer with the covering property of 2.7(1)
    ([allard_besicovitch_property]); [allard_2_7_1] supplies one. The
    proof in the blueprint uses only that property. The standing
    hypothesis 1 ≤ k of Allard's section 7 is included. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  Hom MetricClosedBalls MetricSubsetBackground EuclideanBallVolume MetricDensities
  PartialFunctionUP MeasureDensity SummableRealFunctionUP NormDifferentialUP NormRegularity
  RealNormUP HilbertFormCompactness RealPower RealExponentialSealed TopologicalBorel
  CenteredBallCoverUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardIsoperimetricStatement.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation exp := (@RealExponential.exponential R).

(** Source for [allard_besicovitch_property]: Allard 2.7(1), p. 426,
    blueprint al:2.7(1): the covering property of the positive integer
    β(n): every family of closed balls with radii below a bound, centred
    at each point of A, has β(n) disjointed subfamilies covering A.
    The form is that of [allard_2_7_1]. Definition. *)
Definition allard_besicovitch_property (b : nat) : Prop :=
  forall (A : set X) (F : set (set X)) (rho : R),
    0 < rho -> is_small_closed_ball_family rho F -> has_small_centered_balls rho F A ->
    exists G : 'I_b -> set (set X), is_finite_disjoint_ball_cover F A G.

(** Source for [allard_isoperimetric_constant]: blueprint, miniremark of
    section 7 (sections6to8.tex): c_1 = β(n) e k^{-1} α(k)^{-1/k}.
    Definition. *)
Definition allard_isoperimetric_constant (b : nat) : R :=
  b%:R * exp 1 / k%:R * real_power alpha (- k%:R^-1).

(** Source for [is_scalar_test_function]: Allard 2.5, p. 423, and
    Federer 4.1.1, p. 344: φ ∈ D(W, R) is of class ∞ on the open set W
    and its support W ∩ Clos {x : φ(x) ≠ 0} is compact; Dφ is its
    differential on W. Definition. *)
Definition is_scalar_test_function (W : set X) (phi : X -> R^o) (Dphi : X -> Hom E R^o) :
    Prop :=
  [/\ open W, norm_class_all_orders hN hS W phi,
    (forall x, W x -> has_norm_differential N abs W phi x (Dphi x)) &
    compact [set x | W x /\ closure [set y : X | phi y <> 0] x]].

(** Source for [allard_7_1_statement]: Allard 7.1, p. 460, as corrected
    in blueprint al:7.1 (sections6to8.tex, l. 776) and rem:7.1: if W is
    an open subset of R^n, V ∈ V_k(W), ‖δV‖ is a Radon measure on W,
    φ ∈ D(W, R), φ ≥ 0, and A = W ∩ {x : φ(x) Θ^{*k}(‖V‖, x) ≥ 1}, then
    A is a Borel set and
      ∫_A φ d‖V‖ ≤ c_1 (∫ φ d‖V‖)^{1/k}
                   (∫ φ d‖δV‖ + ∫ |S(grad φ(x))| dV(x, S)).
    The integral ∫ φ d‖V‖ is finite because spt φ is a compact subset of
    W; its power is taken of the real value. Exact statement. *)
Definition allard_7_1_statement : Prop :=
  forall b : nat, (0 < b)%N -> allard_besicovitch_property b ->
  forall (W : set X) (V : set (L W) -> \bar R) (phi : X -> R^o) (Dphi : X -> Hom E R^o)
      (grad : X -> E),
    (1 <= k)%N -> open W -> @allard_local_varifold R n k W V ->
    let mu := varifold_weight (@allard_local_to_ambient R n k W V) in
    let variation := @allard_local_total_first_variation R n k W V in
    (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
    is_scalar_test_function W phi Dphi -> (forall x, W x -> 0 <= phi x) ->
    (forall x w, W x -> Dphi x w = euclidean_inner_product (grad x) w) ->
    let A := [set x | W x /\ (1 <= (phi x)%:E * upper_metric_density k mu x)%E] in
    let tilt z := N ((set_val (set_val z).2 : Hom E E) (grad (set_val z).1)) in
    borel_set A /\
    (measure_with_density mu (real_total_integrand phi) A <=
      (allard_isoperimetric_constant b *
        real_power (fine (measure_with_density mu (real_total_integrand phi) W)) k%:R^-1)%:E *
      (measure_with_density variation (real_total_integrand phi) W +
        measure_with_density V (real_total_integrand (tilt : L W -> R)) setT))%E.

End AllardIsoperimetricStatement.
