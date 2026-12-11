(** Federer (1969), 4.2.19, pp. 415-417: "If R in I_m(R^n), delta > 0
    and either m = 0 or dR in P_(m-1)(R^n), then there exist
    S in I_(m+1)(R^n) and a diffeomorphism g of class 1 mapping R^n
    onto R^n such that g# R - dS in P_m(R^n), N(S) < delta,
    spt S c {x : dist(x, spt R) <= delta}, Lip(g) <= 1 + delta,
    Lip(g^-1) <= 1 + delta, |g(x) - x| <= delta for x in R^n,
    g(x) = x whenever x in spt dR or dist(x, spt R) >= delta."
    The statement is [polyhedral_straightening_4_2_19_statement]
    (PolyhedralStraighteningStatement.v).  The proof uses the deformation
    theorem 4.2.9 in degree m, through (1), (2), (4), (6) and (8), p. 417;
    [federer_4_2_19_of_deformation] takes the statement of 4.2.9 as
    hypothesis, and [federer_4_2_19] discharges it by [federer_4_2_9]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws DeformationTheoremStatement DeformationTheoremPolyhedral
  PolyhedralStraighteningStatement PolyhedralStraighteningZero
  PolyhedralStraighteningReduction PolyhedralStraighteningCovering
  PolyhedralStraighteningLocalStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section PolyhedralStraighteningTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.

(** Source for [federer_4_2_19_of_deformation]: Federer 4.2.19,
    pp. 415-417, in degree m, under the statement of the deformation
    theorem 4.2.9 (pp. 406-408) in degree m, which the proof uses on
    p. 417; in case m = 0 the proof on p. 416 takes S = 0 and g = 1. *)
Theorem federer_4_2_19_of_deformation (m : nat) :
  deformation_theorem_4_2_9_statement h2 n m ->
  polyhedral_straightening_4_2_19_statement h2 n m.
Proof.
case: m=> [|j] h429; first exact: federer_4_2_19_zero.
apply: (polyhedral_straightening_of_covering h429).
apply: polyhedral_straightening_covering_of_local.
exact: straightening_local_step.
Qed.

(** Source for [federer_4_2_19]: Federer 4.2.19, pp. 415-417, in every
    degree m, with the deformation theorem 4.2.9 (pp. 406-408) given by
    [federer_4_2_9]. *)
Theorem federer_4_2_19 (m : nat) :
  polyhedral_straightening_4_2_19_statement h2 n m.
Proof. exact: federer_4_2_19_of_deformation (federer_4_2_9 h2 n m). Qed.
End PolyhedralStraighteningTheorem.
