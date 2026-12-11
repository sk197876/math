(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.6 (lem:sphere), first part: the statement of 3.6(1)
    (eq:sphere:test),

      ∫_J ϱ(s) (Σ_s(Dg) - τ_s(g)) dL^1 s
        = ∫_U ϱ(|x|) |Du(x)|^{n-2} g(u(x)) • Du(x)(|x|^{-1} x) dL^n x

    whenever ϱ ∈ D(J, R) and g ∈ C^1_c(R^{n+1}, R^{n+1}), where
    J = {s : 0 < s < 1}, and the boundedness of
    [J ∋ s ↦ Σ_s(Dg) - τ_s(g)] asserted in the second part of the proof
    of 3.6. The statements are fixed here; they are proved in
    HsysSphereTest.v as [hsys_3_6_test] and [hsys_3_6_test_bounded].

    Forms of the objects. The standing hypotheses of 3.1 are 2 <= n,
    0 <= h, the weak solution of 2.4 ([hsys_weak_solution]) and the Borel
    representatives u, Du. A test function ϱ ∈ D(J, R) (Federer 4.1.1,
    p. 344, with J in place of U) is a real function of class ∞ on R in
    the sense of Federer 3.1.11, p. 220 ([norm_class_all_orders]) which
    vanishes outside a segment [a, b] with 0 < a <= b < 1; this is
    spt ϱ ⊆ [a, b] ⊆ J. Σ_s and τ_s are [hsys_Sigma_value] and
    [hsys_tau_value] of HsysPushBounds.v. The equality of the two
    integrals of 3.6(1) is the existence of a common value A, with both
    integrands summable (Federer 2.4.2, p. 81). The integrand on U is
    ϱ(|x|) times the integrand of β_ρ(g) of HsysSphereValues.v with v = u. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts EuclideanLebesgueDimensions LebesgueScalarMeasure
  ExtendedRealOrderTopology PartialFunctionUP MeasureUP MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP BorelFunctionUP TopologicalBorel
  ContinuousMultilinearUP ContinuousMultilinearSealed NormRegularity.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting HsysPushBounds HsysC1c.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereTestStatement.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).

(** Source for [hsys_interval_J]: Kolasiński (2026), 3.6, the open
    interval J = {s : 0 < s < 1}. *)
Definition hsys_interval_J : set (real_line_metric R) :=
  [set s : R | 0 < s < 1].

(** Source for [hsys_3_6_test_statement]: Kolasiński (2026), 3.6(1)
    (eq:sphere:test), under the standing hypotheses of 3.1: for
    ϱ ∈ D(J, R) and g ∈ C^1_c(R^{n+1}, R^{n+1}) there is a number A such
    that ∫_J ϱ(s) (Σ_s(Dg) - τ_s(g)) dL^1 s = A and
    ∫_U ϱ(|x|) |Du(x)|^{n-2} g(u(x)) • Du(x)(|x|^{-1} x) dL^n x = A. *)
Definition hsys_3_6_test_statement : Prop :=
  forall (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
      (rho : R -> R) (a b : R) (g : Z -> Z) (Dg : Z -> Hom Z Z),
    (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
    is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
    norm_class_all_orders GS GS (fun _ => True) (rho : R^o -> R^o) ->
    0 < a -> a <= b -> b < 1 -> (forall s, ~ (a <= s <= b) -> rho s = 0) ->
    hsys_C1c g Dg ->
    exists A : R,
      is_measure_integral (measure_restrict L1 hsys_interval_J)
        (real_total_integrand (fun s => rho s *
          (hsys_Sigma_value u Du s Dg - hsys_tau_value H u Du s g))) A%:E /\
      is_measure_integral (measure_restrict Leb (hsys_ball 0 1 : set T))
        (real_total_integrand (fun x => rho (NX x) *
          (hsys_hom_norm (Du x) ^+ (n - 2) *
            dotZ (g (u x)) (Du x ((NX x)^-1 *: x))))) A%:E.

(** Source for [hsys_3_6_test_bounded_statement]: Kolasiński (2026),
    proof of 3.6, second paragraph: the function mapping s ∈ J onto
    Σ_s(Dg) - τ_s(g) is bounded, for g ∈ C^1_c(R^{n+1}, R^{n+1}). *)
Definition hsys_3_6_test_bounded_statement : Prop :=
  forall (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
      (g : Z -> Z) (Dg : Z -> Hom Z Z),
    (2 <= n)%N -> 0 <= h -> hsys_weak_solution h H u Du ->
    is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
    hsys_C1c g Dg ->
    exists c : R, forall s, hsys_interval_J s ->
      `|hsys_Sigma_value u Du s Dg - hsys_tau_value H u Du s g| <= c.

End SphereTestStatement.
