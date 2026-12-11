(** Federer (1969), 4.2.26, pp. 425, 432. Currents agreeing
    in an ordinary germ have the same modular support there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentSupportNegate
  CurrentSupportLinearUnion IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentMonotone FlatChainsModNuCongruence
  FlatChainsModNuRepresentative FlatChainsModNuSplit NuDeformationMassZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldModularSupportLocal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation GIF := (@is_integral_flat_current R h2 n U hU m).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation sptNu := (@nu_support R h2 n U hU nu m).
Local Notation Cong := (@nu_congruent R h2 n U hU nu m).

(** Source for [nu_submanifold_modular_support_congruent]: the
    intersection on p. 425 depends on the modular class alone. *)
Lemma nu_submanifold_modular_support_congruent (T S : C) :
  Cong T S -> sptNu T = sptNu S.
Proof.
move=> hTS; apply/seteqP; split=> x hx V hV hEq.
  exact: hx V hV (nu_congruent_trans hEq (nu_congruent_sym hTS)).
exact: hx V hV (nu_congruent_trans hEq hTS).
Qed.

(** Source for [nu_submanifold_modular_support_avoid]:
    A point outside the intersection on p. 425 has a congruent
    integral flat representative missing that point. *)
Lemma nu_submanifold_modular_support_avoid (T : C) (x : X) :
  ~ sptNu T x <-> exists S : C, GIF S /\ Cong S T /\ ~ spt S x.
Proof.
split.
- move=> hNo; apply: contrapT => hNone; apply: hNo=> S hSI hST.
  apply: contrapT => hOff; apply: hNone.
  by exists S.
move=> [S [hSI [hST hOff]]] hAt.
exact: hOff (hAt S hSI hST).
Qed.

(** Source for [nu_submanifold_modular_support_local]: the support
    definition on p. 425 is compatible with ordinary germ agreement.
    Add the ordinary difference to a representative missing the point
    when localizing a chart for the constancy on p. 432. *)
Lemma nu_submanifold_modular_support_local (T S : C) (x : X) :
  GIF T -> GIF S -> ~ spt (T - S) x -> (sptNu T x <-> sptNu S x).
Proof.
move=> hTI hSI hTS.
have hForward (P Q : C) : GIF P -> GIF Q -> ~ spt (P - Q) x ->
    sptNu P x -> sptNu Q x.
  move=> hP hQ hOff hPX; apply: contrapT => hQX.
  have [Y [hYI [hYQ hYS]]] := (nu_submanifold_modular_support_avoid Q x).1 hQX.
  pose D := P - Q.
  have hDI := nu_gif_sub hP hQ.
  have hDYI : GIF (D + Y).
    have [K hK] := hDI.
    have [L hL] := hYI.
    exists (smooth_compact_union K L).
    apply: integral_flat_current_add_supported.
    - apply: (integral_flat_current_compact_monotone _ hK) => y hy.
      by left.
    - apply: (integral_flat_current_compact_monotone _ hL) => y hy.
      by right.
  have hDD := @nu_deformation_congruent_refl R h2 n U hU nu m D.
  have hDY := @nu_deformation_congruent_add R h2 n U hU nu m
    D D Y Q hDD hYQ.
  have eD : D + Q = P by rewrite /D subrK.
  rewrite eD in hDY.
  have hSupport := hPX (D + Y) hDYI hDY.
  have hUnion := @current_support_linear_union R h2 n m U hU 1 D Y.
  rewrite scale1r in hUnion.
  have [hDX|hYX] := hUnion x hSupport.
  - exact: hOff hDX.
  - exact: (hYS hYX).
split; first exact: hForward T S hTI hSI hTS.
have hST : ~ spt (S - T) x by rewrite -opprB current_support_negate.
exact: hForward S T hSI hTI hST.
Qed.
End NuSubmanifoldModularSupportLocal.
