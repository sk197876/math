(** MK2, proof of Lemma 8.2(t), p. 38: the area-formula step
      "The points of A(x) of positive density have density at least 1,
       and the Jacobian of p on each approximate tangent plane is at most
       1. The area formula and |Dg|^2 ≤ m ‖Dg‖^2 therefore give
       ‖Dg‖^2_{L^2(X ∩ B(0, s))}
         ≤ m Q (1 + L^2) ∫_{A ∩ p^{-1}[X ∩ B(0, s)] × G(n, m)} ‖S − T‖^2 dV(z, S)."

    The step is stated as the property [mk2_area_tilt_inequality] of an
    orthogonal projection p of R^n onto R^m and an m-plane T: for every
    integral varifold V in an open set U, every compact subset K of U,
    every set D ⊆ R^m, every c ≥ 0 and every nonnegative function F on
    R^m such that for L^m almost all y ∈ D there are z ∈ K with p(z) = y
    and Θ^m(‖V‖, z) a positive integer and S = Tan^m(‖V‖, z) with
    F(y) ≤ c ‖S − T‖^2, there holds
      ∫^*_D F dL^m ≤ c ∫_{K × G(n, m)} ‖S − T‖^2 dV(z, S).
    It follows from the area formula (Federer 3.2.20, 3.2.22) for p on the
    rectifiable carrier of V, J_m(p|S) ≤ 1 and Allard 3.5(1)(b), as in
    MK2; that proof is not formalised here, and the property is a
    hypothesis of the theorems that use it (see Section8GradientL2.v).

    Divergences. The left side is the upper integral of F over D (Federer
    2.4.10, [measure_with_density]); the right side is the integral over
    K × G(n, m) rather than over (A ∩ p^{-1}[X ∩ B(0, s)]) × G(n, m),
    which suffices for (t) since K is taken inside the cylinder
    C(T, 0, 3s, 3s) of Ξ(s). ‖·‖ is the operator norm, the integrand of
    [mk2_squared_tilt]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MeasureUP MeasureAlmostUP MeasureDensity PartialFunctionUP MetricDensities
  EuclideanLebesgueDimensions EuclideanHomOperator SummableRealFunctionUP
  MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardCompactnessStatement.
From MK2 Require Import Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientArea.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (m + k))).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ON := (@euclidean_operator_norm R (m + k) (m + k)).

(** Source for [mk2_area_tilt_inequality]: MK2, proof of Lemma 8.2(t),
    p. 38, the inequality obtained from the area formula (header).
    Definition of the property. *)
Definition mk2_area_tilt_inequality (T : G) (p : Hom E Em) : Prop :=
  forall (U : set X) (V : set (Loc U) -> \bar R) (K : set X) (D : set Xm) (F : Em -> R) (c : R),
    open U -> @is_local_integral_varifold R (m + k) m U V -> compact K -> K `<=` U ->
    0 <= c -> (forall y, 0 <= F y) ->
    measure_almost_everywhere_on Leb D [set y | exists (z : X) (S : G),
      [/\ K z, p z = y,
        exists2 j : nat, (0 < j)%N &
          partial_function_graph (metric_density m (local_varifold_weight V)) z (j%:R)%:E,
        partial_function_graph (@approximate_tangent_plane R (m + k) m
          (local_varifold_weight V)) z S &
        F y <= c * ON ((set_val S : Hom E E) - set_val T) ^+ 2]] ->
    (measure_with_density Leb (real_total_integrand F) D <=
      c%:E * mk2_squared_tilt T (@allard_local_to_ambient R (m + k) m U V) K)%E.

End GradientArea.
