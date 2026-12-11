(** Federer (1969), 4.2.25, pp. 420-421: indecomposable integral
    currents.  This file contains the definition (a) and the exact
    forms of the observation, of its consequence and of the
    decomposition theorem; nothing is proved here.

    Printed text, p. 420.  "A current T in I_m(R^n) is called
    indecomposable if and only if there exists no R in I_m(R^n) with
      R != 0 != T - R   and   N(T) = N(R) + N(T - R).
    It may be shown that for every T in I_m(R_n) there exists a
    sequence of indecomposable currents T_i in I_m(R^n) such that
      T = sum_(i=1)^oo T_i   and   N(T) = sum_(i=1)^oo N(T_i).
    A key to the proof is the observation:
      If R in I_(m,K)(R^n), K is convex and N(R) < 1, then
        script-F_K(R) <= c N(R)^((m+1)/m)
      where c = 9 (2 n^(2m+2))^4."
    Page 421.  "Our observation has the following consequence:
      If T in I_(m,K)(R^n), K is convex and script-F_K(T) >
      c N(T) eps^(1/m), then there exists no sequence of currents
      R_i in I_(m,K)(R^n) such that
        T = sum_(i=1)^oo R_i,  N(T) = sum_(i=1)^oo N(R_i),
        N(R_i) <= eps for all i."

    Formal reading.  The currents are those of the whole space R^n.
    The letter R denotes the real field in Rocq, so Federer's R is
    written Q.  N is [current_normal_mass] (4.1.7, p. 358) and
    script-F_K is [IntegralFlatSize.value] (4.1.24, p. 382); K is a
    compact index whose carrier is convex in the sense of
    [is_inner_convex] (1.7.13, p. 37); script-F_K is defined for
    compact K only.  The series sum T_i of currents is the limit of
    its partial sums on every test form
    ([is_current_weak_sequence_limit], 4.1.12, p. 368); the series of
    the numbers N(T_i) is the sum of 2.1.1(3), p. 52
    ([nonnegative_sum]).  The sequences are indexed from 0.  The
    observation and its consequence concern positive degrees m, in
    which the exponents (m+1)/m and 1/m are defined.  In "I_m(R_n)"
    on p. 420 the subscript n is a misprint for the superscript n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentMassSealed NormalCurrentsUP
  CurrentWeakSequenceLimit RectifiableCurrentApproximationUP
  IntegralCurrentClassesUP IntegralFlatSizeSealed NonnegativeSum
  RealPower ExtendedPositivePower BoundaryRectifiabilityIsoperimetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurrentStatement.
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
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation Weak p u T :=
  (@is_current_weak_sequence_limit R h2 n p Full hFull u T).

(** Source for [is_indecomposable_current]: Federer 4.2.25, p. 420:
    "A current T in I_m(R^n) is called indecomposable if and only if
    there exists no R in I_m(R^n) with R != 0 != T - R and
    N(T) = N(R) + N(T - R)."  Definition; Federer's R is Q here. *)
Definition is_indecomposable_current m (T : C m) : Prop :=
  integral m T /\
  ~ exists Q : C m, [/\ integral m Q, Q <> 0, T - Q <> 0 &
      N m T = (N m Q + N m (T - Q))%E].

(** Source for [indecomposable_observation_constant]: Federer 4.2.25,
    p. 420: "c = 9 (2 n^(2m+2))^4"; here 2 n^(2m+2) is the constant
    gamma of 4.2.10, p. 408, for currents of degree m
    ([isoperimetric_4_2_10_constant]).  Definition. *)
Definition indecomposable_observation_constant (m : nat) : R :=
  9 * (@isoperimetric_4_2_10_constant R n m) ^+ 4.

(** Source for [indecomposable_observation_statement]: Federer 4.2.25,
    p. 420: "If R in I_(m,K)(R^n), K is convex and N(R) < 1, then
    script-F_K(R) <= c N(R)^((m+1)/m) where c = 9 (2 n^(2m+2))^4", in
    degree m = j + 1, for every proof that R belongs to
    script-F_(m,K)(R^n).  Federer's R is Q here.  Definition. *)
Definition indecomposable_observation_statement (j : nat) : Prop :=
  forall K : Index, is_inner_convex (smooth_compact_carrier K) ->
  forall Q : C j.+1, Integral j.+1 K Q -> (N j.+1 Q < 1%:E)%E ->
  forall hQ : IFlat j.+1 K Q,
  ((Size j.+1 K Q hQ)%:E <=
    (indecomposable_observation_constant j.+1)%:E *
    extended_positive_power (N j.+1 Q) (j.+2%:R / j.+1%:R))%E.

(** Source for [indecomposable_consequence_statement]: Federer 4.2.25,
    p. 421: "If T in I_(m,K)(R^n), K is convex and script-F_K(T) >
    c N(T) eps^(1/m), then there exists no sequence of currents
    R_i in I_(m,K)(R^n) such that T = sum R_i, N(T) = sum N(R_i),
    N(R_i) <= eps for all i", in degree m = j + 1 and for every
    eps >= 0.  Definition. *)
Definition indecomposable_consequence_statement (j : nat) : Prop :=
  forall K : Index, is_inner_convex (smooth_compact_carrier K) ->
  forall (T : C j.+1) (hT : IFlat j.+1 K T) (eps : R),
  Integral j.+1 K T -> 0 <= eps ->
  ((indecomposable_observation_constant j.+1)%:E * N j.+1 T *
    (real_power eps (j.+1%:R)^-1)%:E < (Size j.+1 K T hT)%:E)%E ->
  ~ exists u : nat -> C j.+1,
    [/\ forall i, Integral j.+1 K (u i),
      Weak j.+1 (fun k => \sum_(i < k) u i) T,
      N j.+1 T = nonnegative_sum setT (fun i => N j.+1 (u i)) &
      forall i, (N j.+1 (u i) <= eps%:E)%E].

(** Source for [indecomposable_decomposition_statement]: Federer
    4.2.25, p. 420: "for every T in I_m(R_n) there exists a sequence
    of indecomposable currents T_i in I_m(R^n) such that
    T = sum_(i=1)^oo T_i and N(T) = sum_(i=1)^oo N(T_i)", with the
    misprint R_n read as R^n.  Definition. *)
Definition indecomposable_decomposition_statement (m : nat) : Prop :=
  forall T : C m, integral m T ->
  exists u : nat -> C m,
    [/\ forall i, is_indecomposable_current (u i),
      Weak m (fun k => \sum_(i < k) u i) T &
      N m T = nonnegative_sum setT (fun i => N m (u i))].
End IndecomposableCurrentStatement.
