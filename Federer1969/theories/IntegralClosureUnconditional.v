(** Federer (1969), 4.2.16, pp. 413-414, Closure theorem, without
    additional hypotheses: the isoperimetric inequality 4.2.10, p. 408
    ([federer_4_2_10]), in R^n and in R^(j+1) for every degree j,
    discharges [integral_closure_isoperimetric_hypotheses], the premise
    of [federer_4_2_16_1], [federer_4_2_16_2], [federer_4_2_16_3] and
    [federer_4_2_16]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import BoundaryRectifiabilityIsoperimetric
  IntegralClosureStatements IntegralClosureTheorem
  IntegralIsoperimetricTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section IntegralClosureUnconditional.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.

(** Source for [integral_closure_isoperimetric_hypotheses_hold]:
    supporting lemma; the statement of 4.2.10, p. 408, used in the proof
    of 4.2.16, pp. 413-414, holds in every degree j, in R^n and in
    R^(j+1) ([federer_4_2_10]). *)
Lemma integral_closure_isoperimetric_hypotheses_hold m :
  @integral_closure_isoperimetric_hypotheses R h2 n m.
Proof.
by move=> j _; split; [exact: (@federer_4_2_10 R h2 n j) |
  exact: (@federer_4_2_10 R h2 j.+1 j)].
Qed.

(** Source for [federer_4_2_16_1_unconditional]: Federer 4.2.16(1),
    p. 413, direct formalisation: "I_{m,K}(R^n) is F_K closed in
    N_{m,K}(R^n)" for every compact Lipschitz neighbourhood retract K
    and every m. *)
Theorem federer_4_2_16_1_unconditional m :
  @integral_closure_flat_statement R h2 n m.
Proof.
exact (@federer_4_2_16_1 R h2 n m
  (@integral_closure_isoperimetric_hypotheses_hold m)).
Qed.

(** Source for [federer_4_2_16_2_unconditional]: Federer 4.2.16(2),
    p. 413, direct formalisation: "R_{m+1,K}(R^n) cap
    {S: M(boundary S) < oo} = I_{m+1,K}(R^n)". *)
Theorem federer_4_2_16_2_unconditional m :
  @integral_closure_boundary_statement R h2 n m.
Proof.
exact (@federer_4_2_16_2 R h2 n m
  (@integral_closure_isoperimetric_hypotheses_hold m)).
Qed.

(** Source for [federer_4_2_16_3_unconditional]: Federer 4.2.16(3),
    p. 413, direct formalisation: "F_{m,K}(R^n) cap {T: M(T) < oo} =
    R_{m,K}(R^n)". *)
Theorem federer_4_2_16_3_unconditional m :
  @integral_closure_mass_statement R h2 n m.
Proof.
exact (@federer_4_2_16_3 R h2 n m
  (@integral_closure_isoperimetric_hypotheses_hold m)).
Qed.

(** Source for [federer_4_2_16_unconditional]: Federer 4.2.16,
    pp. 413-414, Closure theorem, direct formalisation of assertions (1),
    (2) and (3) together. *)
Theorem federer_4_2_16_unconditional m :
  @integral_closure_flat_statement R h2 n m /\
  @integral_closure_boundary_statement R h2 n m /\
  @integral_closure_mass_statement R h2 n m.
Proof.
exact (@federer_4_2_16 R h2 n m
  (@integral_closure_isoperimetric_hypotheses_hold m)).
Qed.

End IntegralClosureUnconditional.
