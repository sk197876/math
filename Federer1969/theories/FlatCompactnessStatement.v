(** Federer (1969), 4.2.17, p. 414, and 4.2.18, p. 415: the statements of
    the compactness theorem and of its corollary, as propositions.
    Nothing is proved here; the file fixes the exact form of the
    statements, which are proved in FlatCompactnessTheorem.v and
    FlatCompactnessCorollary.v.
    Printed statement of 4.2.17.  "If K is a compact Lipschitz
    neighborhood retract in R^n, m is a nonnegative integer and
    0 <= c < oo, then:
    (1) N_(m,K)(R^n) n {T: N(T) <= c} is F_K compact.
    (2) I_(m,K)(R^n) n {T: N(T) <= c} is script-F_K compact."
    Printed statement of 4.2.18.  "If T in script-F_(m,K)(R^n), then
    script-F_K(T) is the least number in the set
    {M(T - dS) + M(S): S in script-R_(m+1,K)(R^n),
     T - dS in script-R_(m,K)(R^n)}."
    Formal reading.  The currents are those of the whole space R^n.
    K is a compact index ([smooth_compact_set]) whose carrier is a
    Lipschitz neighbourhood retract of R^n in the sense of 4.1.29, p. 386
    ([is_metric_lipschitz_neighbourhood_retract]), as in the statement of
    4.2.16 (IntegralClosureStatements.v).  N is [current_normal_mass] of
    4.1.7, p. 358.  By 4.1.12, p. 368, N_(m,K)(R^n) is contained in the
    normed space F_(m,K)(R^n) with norm F_K ([flat_current_space] with
    [flat_current_norm]); "F_K compact" is compactness of the
    corresponding subset of this metric space.  By 4.1.24, p. 381,
    I_(m,K)(R^n) is contained in the group script-F_(m,K)(R^n) with the
    metric script-F_K ([integral_flat_current_metric]); "script-F_K
    compact" is compactness of the corresponding subset of this metric
    space.  Each assertion is also stated in sequential form: every
    sequence in the set has a subsequence converging to a member of the
    set, in F_K ([is_current_flat_sequence_limit] of 4.1.14) and in
    script-F_K ([is_integral_flat_sequence_limit] of 4.1.24)
    respectively.  The corollary 4.2.18 is stated for the K of 4.2.17,
    on which its proof rests.  "The least number in the set" is stated
    as attainment by some S together with the lower bound for all S. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed NormalCurrentsUP FlatCurrentSpaces
  CurrentFlatSequenceLimitUP RectifiableCurrentApproximationUP
  IntegralCurrentClassesUP IntegralCurrentGroupSpaces IntegralFlatSizeSealed
  IntegralFlatCurrentMetric IntegralFlatSequenceLimitUP LipschitzUP
  LipschitzNeighbourhoodRetractUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation Normal p K T :=
  (@normal_currents_supported_in R h2 n Full hFull p K T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation FM p K := (real_norm_metric_space
  (@flat_current_norm_is_norm R h2 n p Full hFull K)).
Local Notation incF p K := (@flat_current_inclusion R h2 n p Full hFull K).
Local Notation IM p K := (@integral_flat_current_metric R h2 n p Full hFull K).
Local Notation incI p K :=
  (@integral_flat_current_inclusion R h2 n p Full hFull K).

(** Source for [flat_compactness_normal_set]: the set
    N_(m,K)(R^n) n {T: N(T) <= c} of Federer 4.2.17(1), p. 414, in the
    normed space F_(m,K)(R^n) of 4.1.12, p. 368. *)
Definition flat_compactness_normal_set (m : nat) (K : Index) (c : R) :
    set (FM m K) :=
  [set z | Normal m K (incF m K z) /\ (N m (incF m K z) <= c%:E)%E].

(** Source for [flat_compactness_integral_set]: the set
    I_(m,K)(R^n) n {T: N(T) <= c} of Federer 4.2.17(2), p. 414, in the
    metric group script-F_(m,K)(R^n) of 4.1.24, p. 381. *)
Definition flat_compactness_integral_set (m : nat) (K : Index) (c : R) :
    set (IM m K) :=
  [set z | Integral m K (incI m K z) /\ (N m (incI m K z) <= c%:E)%E].

(** Source for [flat_compactness_4_2_17_1_statement]: Federer 4.2.17(1),
    p. 414: "If K is a compact Lipschitz neighborhood retract in R^n, m
    is a nonnegative integer and 0 <= c < oo, then:
    (1) N_(m,K)(R^n) n {T: N(T) <= c} is F_K compact." *)
Definition flat_compactness_4_2_17_1_statement (m : nat) : Prop :=
  forall (K : Index) (c : R), Retract K -> 0 <= c ->
    compact (@flat_compactness_normal_set m K c).

(** Source for [flat_compactness_4_2_17_2_statement]: Federer 4.2.17(2),
    p. 414: "If K is a compact Lipschitz neighborhood retract in R^n, m
    is a nonnegative integer and 0 <= c < oo, then: ...
    (2) I_(m,K)(R^n) n {T: N(T) <= c} is script-F_K compact." *)
Definition flat_compactness_4_2_17_2_statement (m : nat) : Prop :=
  forall (K : Index) (c : R), Retract K -> 0 <= c ->
    compact (@flat_compactness_integral_set m K c).

(** Source for [flat_compactness_4_2_17_1_sequence_statement]: Federer
    4.2.17(1), p. 414, in sequential form: every sequence in
    N_(m,K)(R^n) n {T: N(T) <= c} has a subsequence which converges in
    F_K (4.1.14, p. 370) to a member of this set. *)
Definition flat_compactness_4_2_17_1_sequence_statement (m : nat) : Prop :=
  forall (K : Index) (c : R), Retract K -> 0 <= c ->
  forall u : nat -> C m,
    (forall i, Normal m K (u i) /\ (N m (u i) <= c%:E)%E) ->
  exists (s : nat -> nat) (T : C m),
    [/\ forall i, (s i < s i.+1)%N,
      Normal m K T /\ (N m T <= c%:E)%E &
      @is_current_flat_sequence_limit R h2 n m Full hFull K
        (fun i => u (s i)) T].

(** Source for [flat_compactness_4_2_17_2_sequence_statement]: Federer
    4.2.17(2), p. 414, in sequential form: every sequence in
    I_(m,K)(R^n) n {T: N(T) <= c} has a subsequence which converges in
    script-F_K (4.1.24, p. 382) to a member of this set. *)
Definition flat_compactness_4_2_17_2_sequence_statement (m : nat) : Prop :=
  forall (K : Index) (c : R), Retract K -> 0 <= c ->
  forall u : nat -> C m,
    (forall i, Integral m K (u i) /\ (N m (u i) <= c%:E)%E) ->
  exists (s : nat -> nat) (T : C m),
    [/\ forall i, (s i < s i.+1)%N,
      Integral m K T /\ (N m T <= c%:E)%E &
      @is_integral_flat_sequence_limit R h2 n m Full hFull K
        (fun i => u (s i)) T].

(** Source for [flat_compactness_4_2_18_statement]: Federer 4.2.18,
    p. 415: "If T in script-F_(m,K)(R^n), then script-F_K(T) is the
    least number in the set {M(T - dS) + M(S): S in
    script-R_(m+1,K)(R^n), T - dS in script-R_(m,K)(R^n)}", for K as in
    4.2.17. *)
Definition flat_compactness_4_2_18_statement (m : nat) : Prop :=
  forall K : Index, Retract K -> forall (T : C m) (hT : IFlat m K T),
  (exists S : C m.+1, [/\ Rect m.+1 K S, Rect m K (T - bd m S) &
    (M m (T - bd m S) + M m.+1 S)%E = (Size m K T hT)%:E]) /\
  (forall S : C m.+1, Rect m.+1 K S -> Rect m K (T - bd m S) ->
    ((Size m K T hT)%:E <= M m (T - bd m S) + M m.+1 S)%E).

End FlatCompactnessStatement.
