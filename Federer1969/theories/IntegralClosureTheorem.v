(** Federer (1969), 4.2.16, pp. 413–414, Closure theorem: if K is a
    compact Lipschitz neighbourhood retract in R^n and m is a nonnegative
    integer, then
    (1) I_(m,K)(R^n) is F_K closed in N_(m,K)(R^n);
    (2) R_(m+1,K)(R^n) cap {S : M(boundary S) < oo} = I_(m+1,K)(R^n);
    (3) F_(m,K)(R^n) cap {T : M(T) < oo} = R_(m,K)(R^n).

    The proof of (1) is by induction on m: the case m = 0 is
    IntegralClosureZeroAtoms, the step from m - 1 to m is
    IntegralClosurePositive.  Then (1) implies (2) and (2) implies (3)
    in each degree (IntegralClosureStatements, first paragraph of the
    proof).  The theorem is proved under the statement of 4.2.10, p. 408,
    in every degree j < m, both in R^n and in R^(j+1)
    ([integral_closure_isoperimetric_hypotheses]): the induction uses
    4.2.10 in degree m - 1 to fill boundary T, and 4.2.15, pp. 411–413,
    in the library form, uses 4.2.10 in degree m - 1 in R^n and in R^m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import IntegralClosureStatements IntegralClosureZeroAtoms
  IntegralClosurePositive.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section IntegralClosureTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.

(** Source for [integral_closure_hypotheses_lower]: Federer 4.2.16,
    p. 414, "inductively use (1) with m replaced by m - 1": the
    hypotheses (4.2.10 in the degrees j < m) for m = k + 1 contain those
    for m = k.  Supporting lemma for the induction. *)
Lemma integral_closure_hypotheses_lower k :
  @integral_closure_isoperimetric_hypotheses R h2 n k.+1 ->
  @integral_closure_isoperimetric_hypotheses R h2 n k.
Proof. by move=> hIso j hj; apply: hIso; exact: ltnW. Qed.

(** Source for [federer_4_2_16_1]: Federer 4.2.16(1), p. 413,
    "I_{m,K}(R^n) is F_K closed in N_{m,K}(R^n)", with the proof of (1)
    on pp. 413–414 by induction on m.  Direct formalisation for every
    compact Lipschitz neighbourhood retract K and every m, under the
    statement of 4.2.10, p. 408, in the degrees j < m (in R^n and in
    R^(j+1)); the F_K closure is expressed by approximation
    ([integral_closure_flat_statement]). *)
Theorem federer_4_2_16_1 m :
  @integral_closure_isoperimetric_hypotheses R h2 n m ->
  @integral_closure_flat_statement R h2 n m.
Proof.
elim: m => [|k IH] hIso; first exact: integral_closure_flat_zero.
have [hIsoN hIsoTop] := hIso k (ltnSn k).
exact: integral_closure_flat_step
  (IH (integral_closure_hypotheses_lower hIso)) hIsoN hIsoTop.
Qed.

(** Source for [federer_4_2_16_2]: Federer 4.2.16(2), p. 413,
    "R_{m+1,K}(R^n) cap {S: M(boundary S) < oo} = I_{m+1,K}(R^n)", by
    "(1) implies (2)", p. 413.  Direct formalisation under the same
    hypotheses as [federer_4_2_16_1]. *)
Theorem federer_4_2_16_2 m :
  @integral_closure_isoperimetric_hypotheses R h2 n m ->
  @integral_closure_boundary_statement R h2 n m.
Proof.
by move=> hIso; exact: integral_closure_boundary_of_flat
  (federer_4_2_16_1 hIso).
Qed.

(** Source for [federer_4_2_16_3]: Federer 4.2.16(3), p. 413,
    "F_{m,K}(R^n) cap {T: M(T) < oo} = R_{m,K}(R^n)", by "(2) implies
    (3)", p. 413.  Direct formalisation under the same hypotheses as
    [federer_4_2_16_1]. *)
Theorem federer_4_2_16_3 m :
  @integral_closure_isoperimetric_hypotheses R h2 n m ->
  @integral_closure_mass_statement R h2 n m.
Proof.
by move=> hIso; exact: integral_closure_mass_of_boundary
  (federer_4_2_16_2 hIso).
Qed.

(** Source for [federer_4_2_16]: Federer 4.2.16, pp. 413–414, Closure
    theorem, assertions (1), (2) and (3) together.  Direct formalisation
    under the statement of 4.2.10, p. 408, in the degrees j < m (in R^n
    and in R^(j+1)). *)
Theorem federer_4_2_16 m :
  @integral_closure_isoperimetric_hypotheses R h2 n m ->
  @integral_closure_flat_statement R h2 n m /\
  @integral_closure_boundary_statement R h2 n m /\
  @integral_closure_mass_statement R h2 n m.
Proof.
move=> hIso; split; first exact: federer_4_2_16_1 hIso.
by split; [exact: federer_4_2_16_2 hIso | exact: federer_4_2_16_3 hIso].
Qed.
End IntegralClosureTheorem.
