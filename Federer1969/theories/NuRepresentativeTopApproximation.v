(** Federer (1969), 4.2.26, p. 430. In top dimension the
    ordinary boundary term in an integral flat decomposition
    vanishes by 4.1.10. Apply this twice to obtain the actual
    rectifiable correction and its mass estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom ExtendedRealOrderTopology
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentAboveDimension
  CurrentMassSealed CurrentMassFiniteAlgebra RectifiableCurrentApproximationUP
  IntegralCurrentClassesUP FlatChainsModNuSize FlatChainsModNuCongruence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeTopApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set Z.
Hypothesis hU : forall x, U x -> norm_domain_interior NZ U x.
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation Mk m := (@CurrentMass.value R h2 n m U hU).
Local Notation bd := (@current_boundary R h2 n n U hU).
Local Notation Index := (smooth_compact_set hNZ U).
Local Notation Rect K :=
  (@is_rectifiable_current_supported_in R h2 n n U hU K).
Local Notation IFlat K :=
  (@is_integral_flat_current_supported_in R h2 n U hU n K).
Variable K : Index.

(** Source for [nu_top_integral_flat_rectifiable]: in the
    top-dimensional argument of Federer 4.2.26, p. 430, the
    integral flat correction is rectifiable because the higher
    current space is zero by 4.1.10, p. 364. *)
Lemma nu_top_integral_flat_rectifiable (Q : C n) : IFlat K Q -> Rect K Q.
Proof.
move=> [A [B [hA [_ e]]]].
have hB := @current_above_dimension R h2 n n.+1 (ltnSn n) U hU B.
by rewrite e hB linear0 addr0.
Qed.

Variable nu : nat.
Local Notation Fnu := (@nu_flat_size R h2 n U hU K nu n).

(** Source for [nu_top_flat_correction]: the top-dimensional
    choice of R and Q in Federer 4.2.26, p. 430, uses the genuine
    mod-nu size infimum of p. 423. The two higher degree terms
    are removed by 4.1.10, p. 364. *)
Lemma nu_top_flat_correction (T : C n) (e : R) :
  (Fnu T < +oo)%E -> 0 < e ->
  exists A Q : C n, [ /\ Rect K A, Rect K Q, T = A + Q *+ nu &
    (Mk n A < Fnu T + e%:E)%E].
Proof.
move=> hFin he.
have hF := @nu_flat_size_finite_integral_flat R h2 n U hU nu K n T hFin.
have [A [S [[hA [_ [Q [hQ eT]]]] hLt]]] :=
  @nu_flat_size_approximate R h2 n U hU K nu n T hF e he.
have hS := @current_above_dimension R h2 n n.+1 (ltnSn n) U hU S.
exists A, Q; split; first exact: hA.
- exact: nu_top_integral_flat_rectifiable hQ.
- by rewrite eT hS linear0 addr0.
- by rewrite hS current_mass_zero adde0 in hLt.
Qed.
End NuRepresentativeTopApproximation.
