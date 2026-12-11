(** Federer (1969), 4.2.22, p. 418: the statement of the theorem on
    integral flat chains, as a proposition.  Nothing is proved here.
    Printed statement.  "If T in F_m(R^n) and K is a compact subset of
    R^n with spt T c Int K, then T in F_(m,K)(R^n) and for each eps > 0
    there exists
      P in P_m(R^n) with F_K(P - T) <= eps,  M(P) <= M(T) + eps."
    Here F_m, F_(m,K) and F_K are the script F of 4.1.24, pp. 381-382,
    and P_m is the script P of 4.1.22, p. 379.
    Formal reading.  As in the statement of 4.2.21
    (IntegralApproximationStatement.v): the currents are those of the
    whole space R^n; K is a compact subset of R^n ([smooth_compact_set]);
    spt T c Int K means that every point of spt T is an interior point
    of K; F_m(R^n) is [is_integral_flat_current] and F_(m,K)(R^n) is
    [is_integral_flat_current_supported_in] of 4.1.24, p. 381; P_m(R^n)
    is the group of integral polyhedral chains of 4.1.22, p. 379; and
    F_K(P - T) <= eps means that P - T belongs to F_(m,K)(R^n) and that
    its integral flat size of 4.1.24, p. 382, is at most eps.  M is the
    extended real mass of 4.1.7, p. 358. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed IntegralCurrentClassesUP PolyhedralCurrentUnion
  IntegralFlatSizeSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatChainApproximationStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).

(** Source for [flat_chain_approximation_4_2_22_statement]: the
    statement of Federer 4.2.22, p. 418 (Theorem), for currents of
    degree m in R^n: for T in F_m(R^n) and a compact K with
    spt T c Int K, T is in F_(m,K)(R^n), and for each eps > 0 some
    P in P_m(R^n) has P - T in F_(m,K)(R^n), F_K(P - T) <= eps and
    M(P) <= M(T) + eps. *)
Definition flat_chain_approximation_4_2_22_statement (m : nat) : Prop :=
  forall (K : Index) (T : C m),
  @is_integral_flat_current R h2 n Full hFull m T ->
  (forall x, spt m T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  IFlat m K T /\
  forall eps : R, 0 < eps ->
  exists P : C m, [/\ integral_polyhedral m P, IFlat m K (P - T),
    forall hPT : IFlat m K (P - T), Size m K (P - T) hPT <= eps &
    (M m P <= M m T + eps%:E)%E].
End FlatChainApproximationStatement.
