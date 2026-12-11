(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    4.7 (thm:bounded): if 0 <= h < ∞, H and u are as in 2.4,
    0 <= R_0 < ∞, n^{n/2} <= κ < ∞, and |Du(x)|^n <= κ |J u(x)| for L^n
    almost all x ∈ U with |u(x)| > R_0, then
    u ∈ L^∞(U(0, ρ), R^{n+1}) for 0 < ρ < 1.

    The statement is [hsys_theorem_4_7_statement] of HsysWeakSolution.v.
    The proof is the assembly [hsys_4_7_from_regular_radii] of
    HsysBounded.v (Borel representatives as in 3.1, 4.6 with r = 1 and
    the rest of the proof of 4.7), fed with the first sentence of the
    proof, "By 3.6 there is a regular ρ' with ρ < ρ' < 1", which is
    [hsys_regular_above] of HsysSphere.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Kolasinski2026 Require Import HsysWeakSolution HsysSphere HsysBounded.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Source for [hsys_theorem_4_7]: Kolasiński (2026), 4.7 (thm:bounded)
    and its proof: the regular radius ρ' of the first sentence is given
    by 3.6 ([hsys_regular_above]); the remainder of the proof is
    [hsys_4_7_from_regular_radii]. *)
Theorem hsys_theorem_4_7 (R : realType) (n : nat) :
  @hsys_theorem_4_7_statement R n.
Proof.
exact: (hsys_4_7_from_regular_radii
  (fun h H u Du hn hh hW hu hDu => hsys_regular_above hn hh hW hu hDu)).
Qed.
