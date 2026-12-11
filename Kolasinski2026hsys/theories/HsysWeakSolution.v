(** Kolasiński (2026), 2.4 (def:hsys) and the statement of 4.7
    (thm:bounded).

    U = U(0,1) is the open unit ball of R^n. The coefficient H is a Borel
    function on R^{n+1} with |H| ≤ h. A weak solution of the H-system is
    a map u ∈ W^{1,n}(U, R^{n+1}), given with its weak differential Du,
    such that

      ∫_U |Du|^{n-2} Du • Dψ dL^n = ∫_U H(u(x)) J u(x) • ψ(x) dL^n x

    whenever ψ ∈ W^{1,n}_0(U, R^{n+1}) ∩ L^∞(U, R^{n+1}). The equality of
    the two integrals is stated as the existence of a common value; both
    integrands are summable, by Hölder's inequality and 2.5(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanHomInnerCharts EuclideanLebesgueDimensions MeasureUP
  MeasureRestriction MeasureAlmostUP MeasureIntegralUP SummableRealFunctionUP
  BorelFunctionUP TopologicalBorel RealMetricBackground.
From GT2001 Require Import SobolevVectorMaps PotentialMorreyMollification.
From Kolasinski2026 Require Import HsysNotation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakSolution.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation dotZ := (@euclidean_inner_product R n.+1).

(** Source for [hsys_ball]: the open ball U(c, r) = {x : |x - c| < r} of
    R^n, Federer 2.8.1 notation, as used throughout the manuscript. *)
Definition hsys_ball (c : X) (r : R) : set T := [set x : T | NX (x - c) < r].

Local Notation U := (hsys_ball 0 1).
Local Notation hU := (@gt_ball_norm_domain_interior R n 0 1).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation integral f a :=
  (is_measure_integral mu (real_total_integrand f) (a%:E)).

(** Source for [hsys_coefficient]: 2.4, first sentence: H is a Borel
    function on R^{n+1} with |H(y)| ≤ h for y ∈ R^{n+1}. *)
Definition hsys_coefficient (h : R) (H : Z -> R) :=
  is_borel_function (fun y : TZ => (H y : real_line_metric R)) /\
  forall y : Z, `|H y| <= h.

(** Source for [hsys_essentially_bounded]: membership in
    L^∞(A, R^{n+1}) of a map that is L^n measurable on A: |ψ| is bounded
    at L^n almost all points of A (Federer 2.3.1, p. 72, for "almost
    all"). *)
Definition hsys_essentially_bounded (A : set T) (psi : X -> Z) :=
  exists C : R,
    measure_almost_everywhere_on Leb A [set x : T | NZ (psi x) <= C].

(** Source for [hsys_weak_solution]: 2.4 (def:hsys), the identity (1)
    for every test ψ ∈ W^{1,n}_0(U, R^{n+1}) ∩ L^∞(U, R^{n+1}), with
    |Du| and Du • Dψ as in 2.1. *)
Definition hsys_weak_solution (h : R) (H : Z -> R) (u : X -> Z)
    (Du : X -> Hom X Z) :=
  hsys_coefficient h H /\
  is_vector_sobolev_map hU n%:R u Du /\
  forall (psi : X -> Z) (Dpsi : X -> Hom X Z),
    is_vector_zero_trace_sobolev_map hU n%:R psi Dpsi ->
    hsys_essentially_bounded U psi ->
    exists a : R,
      integral (fun x => hsys_hom_norm (Du x) ^+ (n - 2) *
        hsys_hom_inner (Du x) (Dpsi x)) a /\
      integral (fun x => H (u x) * dotZ (hsys_map_J Du x) (psi x)) a.

(** Source for [hsys_theorem_4_7_statement]: 4.7 (thm:bounded). If
    0 ≤ h < ∞, H and u are as in 2.4, 0 ≤ R_0 < ∞, n^{n/2} ≤ κ < ∞,
    and |Du(x)|^n ≤ κ |J u(x)| for L^n almost all x ∈ U with |u(x)| > R_0,
    then u ∈ L^∞(U(0,ρ), R^{n+1}) for 0 < ρ < 1. The standing hypothesis
    n ≥ 2 of the manuscript is the premise [2 <= n]. *)
Definition hsys_theorem_4_7_statement :=
  forall (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
      (R0 kappa : R),
    (2 <= n)%N -> 0 <= h ->
    hsys_weak_solution h H u Du ->
    0 <= R0 -> Num.sqrt (n%:R) ^+ n <= kappa ->
    measure_almost_everywhere_on Leb (U `&` [set x | R0 < NZ (u x)])
      [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)] ->
    forall rho : R, 0 < rho < 1 ->
      hsys_essentially_bounded (hsys_ball 0 rho) u.

End WeakSolution.
