(** Federer (1969), 4.2.26, pp. 424–425, 432. The local
    modular support comparison is compatible with differences
    and with the ordinary boundary on integral flat currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportLinearUnion CurrentSupportNegate
  IntegralCurrentClassesUP FlatChainsModNuCongruence
  FlatChainsModNuRepresentative
  FlatChainsModNuSplit FlatChainsModNuSliceLimit FlatChainsModNuNormalMass
  FlatChainsModNuSplitAlgebra NuDeformationMassZero
  NuSubmanifoldModularSupportLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldModularGerms.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation GIF m := (@is_integral_flat_current R h2 n U hU m).
Local Notation spt m := (@current_support R h2 n U hU m).
Local Notation sptNu m := (@nu_support R h2 n U hU nu m).
Local Notation bd j := (@current_boundary R h2 n j U hU).

Local Notation avoid p :=
  (@nu_submanifold_modular_support_avoid R h2 n nu p U hU).

(** Source for [nu_submanifold_modular_avoid_sub]:
    The difference of two witnesses avoiding a point also avoids
    it, by the intersection defining the modular support on p. 425. *)
Lemma nu_submanifold_modular_avoid_sub m (T S : C m) (x : X) :
  ~ sptNu m T x -> ~ sptNu m S x -> ~ sptNu m (T - S) x.
Proof.
move=> hT hS.
have [P [hPI [hPT hP]]] := (avoid m T x).1 hT.
have [Q [hQI [hQS hQ]]] := (avoid m S x).1 hS.
apply: (avoid m (T - S) x).2.
exists (P - Q); split; first exact: nu_gif_sub hPI hQI.
split; first exact: nu_congruent_sub hPT hQS.
move=> hAt.
have hUnion := @current_support_linear_union R h2 n m U hU (-1) Q P.
rewrite scaleN1r addrC in hUnion.
by case: (hUnion x hAt)=> [hA|hA]; [exact: hQ hA|exact: hP hA].
Qed.

(** Source for [nu_submanifold_modular_avoid_boundary]:
    The boundary of a witness supported away from a point also
    avoids it, by 4.1.7 and the congruence law on p. 424. *)
Lemma nu_submanifold_modular_avoid_boundary j (T : C j.+1) (x : X) :
  GIF j.+1 T -> ~ sptNu j.+1 T x -> ~ sptNu j (bd j T) x.
Proof.
move=> hTI hNo.
have [S [hSI [hST hS]]] := (avoid j.+1 T x).1 hNo.
apply: (avoid j (bd j T) x).2.
exists (bd j S); split; first exact: nu_global_boundary_integral_flat hSI.
split; first exact: nu_congruent_boundary hST.
move=> hAt; apply: hS.
exact: (@current_boundary_support_subset R h2 n j U hU S x hAt).
Qed.

(** Source for [nu_submanifold_modular_avoid_agreement]:
    Two currents differing by a germ supported away modulo nu
    have the same modular support at the point, p. 425. *)
Lemma nu_submanifold_modular_avoid_agreement m (T S : C m) (x : X) :
  ~ sptNu m (T - S) x -> (sptNu m T x <-> sptNu m S x).
Proof.
move=> hD; split.
- move=> hAt; apply: contrapT=> hS.
  have hNeg : ~ sptNu m (S - T) x.
    have e' : S - T = - (T - S) := esym (opprB T S).
    rewrite e'.
    have [Q [hQI [hQD hQ]]] :=
      (avoid m (T - S) x).1 hD.
    have hQNI := nu_gif_neg hQI.
    apply: (avoid m (- (T - S)) x).2.
    exists (-Q); split; first exact hQNI.
    split.
    - have hNZ := @nu_congruent_sub R h2 n U hU nu m 0 0 Q (T - S)
        (@nu_deformation_congruent_refl R h2 n U hU nu m 0) hQD.
      by move: hNZ; rewrite !sub0r.
    by rewrite current_support_negate.
  have hT := @nu_submanifold_modular_avoid_sub m S (S - T) x hS hNeg.
  have e : S - (S - T) = T by rewrite opprB addrCA subrr addr0.
  by apply: hT; rewrite e.
move=> hAt; apply: contrapT=> hT.
have hS := @nu_submanifold_modular_avoid_sub m T (T - S) x hT hD.
have e : T - (T - S) = S by rewrite opprB addrCA subrr addr0.
by apply: hS; rewrite e.
Qed.
End NuSubmanifoldModularGerms.
