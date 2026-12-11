(** Federer (1969), 4.2.9, p. 406: the statement of the deformation
    theorem, as a proposition.  Nothing is proved here; the file fixes
    the exact form of the statement, which is proved as [federer_4_2_9]
    and may be assumed by drafts of later items.

    Printed statement.  Whenever T is in N_m(R^n) and eps > 0 there
    exist P in N_m(R^n), Q in N_m(R^n), S in N_(m+1)(R^n) such that the
    following conditions hold with gamma = 2 n^(2m+2):
    (1) T = P + Q + dS.
    (2) In case m > 0,
          M(P)/eps^m <= gamma [M(T)/eps^m + M(dT)/eps^(m-1)],
          M(dP)/eps^(m-1) <= gamma M(dT)/eps^(m-1),
          M(Q)/eps^m <= gamma M(dT)/eps^(m-1),
          M(S)/eps^(m+1) <= gamma M(T)/eps^m.
    (3) In case m = 0, M(P) <= M(T), Q = 0, M(S)/eps <= gamma M(T).
    (4) spt P u spt S c {x : dist(x, spt T) <= 2 n eps};
        spt dP u spt Q c {x : dist(x, spt dT) <= 2 n eps} if m > 0.
    (5) spt P c mu_eps(W'_m), spt dP c mu_eps(W'_(m-1)) if m > 0, hence
        P is a polyhedral chain.
    (6) If T is an integral current, then P is an integral polyhedral
        chain and Q, S are integral currents.
    (7) If dT is a rectifiable current, then Q is an integral current.
    (8) If dT is a (integral) polyhedral chain, so is Q.
    (9) If T is a (integral) polyhedral chain, so is S.

    Formal reading.  The currents are those of the whole space R^n
    (the open set U = R^n, with every proof of its openness, as in the
    statement of 4.2.10 of BoundaryRectifiabilityIsoperimetric.v).
    Masses are the extended real masses of 4.1.7 ([CurrentMass.value]);
    M(X)/eps^k is written M(X) (eps^k)^-1.  The set
    {x : dist(x, A) <= r} is [euclidean_closed_support_tube A r]
    = A + {v : |v| <= r} of 4.1.18; for the closed sets A = spt T and
    A = spt dT it is the printed distance sublevel when A is nonempty,
    and it is empty when A is empty (dist(x, 0) = oo).  W'_k is
    [cubical_skeleton n k] of 4.2.5 and mu_eps(x) = eps x (4.2.8).
    Polyhedral and integral polyhedral chains are those of 4.1.22
    ([is_polyhedral_current], [is_integral_polyhedral_current]).
    Since d is defined only in positive degree (4.1.7, p. 356), the
    statement is split: degree m = j + 1 carries (1), (2), (4)-(9), and
    degree 0 carries (1), (3), (4)-(6), (9) (in (4), (5) the clauses
    "if m > 0" and the conditions (7), (8) on dT are void for m = 0).
    The two readings of (8) and (9), with and without "integral", are
    separate implications. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentMassSealed NormalCurrentsUP
  IntegralCurrentClassesUP PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  EuclideanClosedSupportTube CubicalSkeleton.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationTheoremStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).

(** Source for [deformation_theorem_constant]: the constant
    gamma = 2 n^(2m+2) of Federer 4.2.9, p. 406. *)
Definition deformation_theorem_constant (m : nat) : R :=
  2 * n%:R ^+ (2 * m + 2).

(** Source for [deformation_dilated_skeleton]: the set mu_eps(W'_k) of
    Federer 4.2.9(5), p. 406, with mu_eps(x) = eps x (4.2.8) and the
    skeleton W'_k of 4.2.5, p. 402. *)
Definition deformation_dilated_skeleton (eps : R) (k : nat) : set X :=
  [set eps *: x | x in @cubical_skeleton R n k].

Variable hU : forall x : X, U x -> norm_domain_interior NX U x.
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation M p T := (@CurrentMass.value R h2 n p U hU T).
Local Notation bd j T := (@current_boundary R h2 n j U hU T).
Local Notation spt p T := (@current_support R h2 n U hU p T).
Local Notation normal p T := (@is_normal_current R h2 n U hU p T).
Local Notation integral p T := (@is_integral_current R h2 n U hU p T).
Local Notation rectifiable p T :=
  (@is_rectifiable_current R h2 n U hU p T).
Local Notation polyhedral p T := (@is_polyhedral_current R h2 n p U hU T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p U hU T).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation gamma := deformation_theorem_constant.

(** Source for [deformation_theorem_conclusions]: the conclusions
    (1), (2), (4)-(9) of Federer 4.2.9, p. 406, for T in N_m(R^n) with
    m = j + 1 > 0, eps > 0 and P, Q in N_m(R^n), S in N_(m+1)(R^n). *)
Record deformation_theorem_conclusions (j : nat) (eps : R)
    (T P Q : C j.+1) (S : C j.+2) : Prop := {
  deformation_theorem_normal :
    [/\ normal j.+1 P, normal j.+1 Q & normal j.+2 S];
  deformation_theorem_decomposition : T = P + Q + bd j.+1 S;
  deformation_theorem_mass : [/\
    (M j.+1 P * ((eps ^+ j.+1)^-1)%:E <=
      (gamma j.+1)%:E * (M j.+1 T * ((eps ^+ j.+1)^-1)%:E +
        M j (bd j T) * ((eps ^+ j)^-1)%:E))%E,
    (M j (bd j P) * ((eps ^+ j)^-1)%:E <=
      (gamma j.+1)%:E * (M j (bd j T) * ((eps ^+ j)^-1)%:E))%E,
    (M j.+1 Q * ((eps ^+ j.+1)^-1)%:E <=
      (gamma j.+1)%:E * (M j (bd j T) * ((eps ^+ j)^-1)%:E))%E &
    (M j.+2 S * ((eps ^+ j.+2)^-1)%:E <=
      (gamma j.+1)%:E * (M j.+1 T * ((eps ^+ j.+1)^-1)%:E))%E];
  deformation_theorem_support :
    spt j.+1 P `|` spt j.+2 S `<=` tube (spt j.+1 T) (2 * n%:R * eps) /\
    spt j (bd j P) `|` spt j.+1 Q `<=`
      tube (spt j (bd j T)) (2 * n%:R * eps);
  deformation_theorem_skeleton : [/\
    spt j.+1 P `<=` deformation_dilated_skeleton eps j.+1,
    spt j (bd j P) `<=` deformation_dilated_skeleton eps j &
    polyhedral j.+1 P];
  deformation_theorem_integral : integral j.+1 T ->
    [/\ integral_polyhedral j.+1 P, integral j.+1 Q & integral j.+2 S];
  deformation_theorem_rectifiable_boundary :
    rectifiable j (bd j T) -> integral j.+1 Q;
  deformation_theorem_polyhedral_boundary :
    (polyhedral j (bd j T) -> polyhedral j.+1 Q) /\
    (integral_polyhedral j (bd j T) -> integral_polyhedral j.+1 Q);
  deformation_theorem_polyhedral :
    (polyhedral j.+1 T -> polyhedral j.+2 S) /\
    (integral_polyhedral j.+1 T -> integral_polyhedral j.+2 S)
}.

(** Source for [deformation_theorem_conclusions_zero]: the conclusions
    (1), (3)-(6), (9) of Federer 4.2.9, p. 406, for T in N_0(R^n),
    eps > 0 and P, Q in N_0(R^n), S in N_1(R^n). *)
Record deformation_theorem_conclusions_zero (eps : R)
    (T P Q : C 0%N) (S : C 1%N) : Prop := {
  deformation_theorem_zero_normal :
    [/\ normal 0%N P, normal 0%N Q & normal 1%N S];
  deformation_theorem_zero_decomposition : T = P + Q + bd 0%N S;
  deformation_theorem_zero_mass : [/\
    (M 0%N P <= M 0%N T)%E, Q = 0 &
    (M 1%N S * (eps^-1)%:E <= (gamma 0%N)%:E * M 0%N T)%E];
  deformation_theorem_zero_support :
    spt 0%N P `|` spt 1%N S `<=` tube (spt 0%N T) (2 * n%:R * eps);
  deformation_theorem_zero_skeleton :
    spt 0%N P `<=` deformation_dilated_skeleton eps 0 /\ polyhedral 0%N P;
  deformation_theorem_zero_integral : integral 0%N T ->
    [/\ integral_polyhedral 0%N P, integral 0%N Q & integral 1%N S];
  deformation_theorem_zero_polyhedral :
    (polyhedral 0%N T -> polyhedral 1%N S) /\
    (integral_polyhedral 0%N T -> integral_polyhedral 1%N S)
}.
End DeformationTheoremStatement.

Section DeformationTheoremStatementDefinition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).

(** Source for [deformation_theorem_4_2_9_statement_positive]: the
    deformation theorem of Federer 4.2.9, p. 406, for currents of
    degree m = j + 1. *)
Definition deformation_theorem_4_2_9_statement_positive (j : nat) : Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : @current_space R h2 n U hU j.+1) (eps : R),
  @is_normal_current R h2 n U hU j.+1 T -> 0 < eps ->
  exists (P Q : @current_space R h2 n U hU j.+1)
    (S : @current_space R h2 n U hU j.+2),
    deformation_theorem_conclusions eps T P Q S.

(** Source for [deformation_theorem_4_2_9_statement_zero]: the
    deformation theorem of Federer 4.2.9, pp. 406 and 408, for currents
    of degree 0. *)
Definition deformation_theorem_4_2_9_statement_zero : Prop :=
  forall (hU : forall x : X, U x -> norm_domain_interior NX U x)
    (T : @current_space R h2 n U hU 0%N) (eps : R),
  @is_normal_current R h2 n U hU 0%N T -> 0 < eps ->
  exists (P Q : @current_space R h2 n U hU 0%N)
    (S : @current_space R h2 n U hU 1%N),
    deformation_theorem_conclusions_zero eps T P Q S.

(** Source for [deformation_theorem_4_2_9_statement]: the deformation
    theorem of Federer 4.2.9, p. 406, for currents of degree m in
    R^n. *)
Definition deformation_theorem_4_2_9_statement (m : nat) : Prop :=
  match m with
  | 0%N => deformation_theorem_4_2_9_statement_zero
  | j.+1 => deformation_theorem_4_2_9_statement_positive j
  end.
End DeformationTheoremStatementDefinition.
