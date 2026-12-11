(** Federer (1969), 4.2.19, pp. 415-416, in degree 0: "In case m = 0 we
    take S = 0 and g = 1_(R^n)."  Then g# R - dS = R, which is in
    P_0(R^n) because I_0(R^n) = R_0(R^n) = P_0(R^n) (4.1.24, p. 381), and
    the remaining conclusions hold trivially. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP NormDiffeomorphismComposition InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP TopologicalGroupUP CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentSupportExtensionality
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  IntegralCurrentUnionGroups PolyhedralCurrentUnion RectifiableZeroPolyhedral
  EuclideanClosedSupportTube CurrentFlatLipschitzPushforwardSealed
  CurrentFlatIdentityPushforward PolyhedralStraighteningStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningZero.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).

(** Source for [polyhedral_straightening_identity_diffeomorphism]:
    supporting lemma; the identity map 1_(R^n) is a diffeomorphism of
    every class mapping R^n onto R^n (3.1.18, p. 229); used for
    Federer 4.2.19, p. 416. *)
Lemma polyhedral_straightening_identity_diffeomorphism k :
  is_norm_diffeomorphism hNX hNX U U (fun x : X => x) (fun x : X => x) k.
Proof.
have hI : norm_bounded_linear NX NX (hom_of_linear (@idfun X)).
  by exists 1; split=> [|v]; rewrite ?ler01 // hom_of_linearE mul1r.
exact: (@norm_linear_diffeomorphism R X X NX NX hNX hNX
  (hom_of_linear idfun) (hom_of_linear idfun) k hI hI
  (fun _ => erefl) (fun _ => erefl)).
Qed.

(** Source for [polyhedral_straightening_identity_lipschitz]: supporting
    lemma; Lip(1_(R^n)) = 1 <= 1 + delta for delta >= 0; used for
    Federer 4.2.19, p. 416. *)
Lemma polyhedral_straightening_identity_lipschitz (delta : R) (x y : X) :
  0 <= delta -> NX (x - y) <= (1 + delta) * NX (x - y).
Proof.
move=> hdelta; rewrite mulrDl mul1r lerDl.
exact: mulr_ge0 hdelta (real_seminorm_nonnegative hNX.1 _).
Qed.

(** Source for [federer_4_2_19_zero]: Federer 4.2.19, p. 415, in degree
    m = 0, with the proof on p. 416: "In case m = 0 we take S = 0 and
    g = 1_(R^n)"; R is in P_0(R^n) since I_0(R^n) = P_0(R^n)
    (4.1.24, p. 381). *)
Theorem federer_4_2_19_zero :
  polyhedral_straightening_4_2_19_statement_zero h2 n.
Proof.
move=> hU T delta hI hdelta.
exists 0, (fun x => x), (fun x => x); split.
- exact: (subgroup_unit (@integral_current_union_subgroup R h2 n 1 U hU)).
- exact: polyhedral_straightening_identity_diffeomorphism.
- move=> hImage hLocal hT.
  rewrite (@current_flat_lipschitz_identity_pushforward R h2 n 0 U hU hImage
    hLocal T hT) raddf0 subr0.
  exact: (rectifiable_zero_polyhedral_union_iff T).1
    (integral_current_is_rectifiable hI).
- by rewrite raddf0 !current_mass_zero adde0 lte_fin.
- move=> x hx.
  by case: ((@current_empty_support_iff_zero R h2 n 1 U hU 0).2 erefl x hx).
- move=> x y; exact: polyhedral_straightening_identity_lipschitz (ltW hdelta).
- move=> x y; exact: polyhedral_straightening_identity_lipschitz (ltW hdelta).
- by move=> x; rewrite subrr (real_seminorm_zero hNX.1) ltW.
- by [].
Qed.
End PolyhedralStraighteningZero.
