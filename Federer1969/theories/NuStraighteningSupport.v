(** Federer (1969), 4.2.19, p. 417, and 4.2.26, pp. 425, 431:
    the support relations for the modular residual and its correction. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals.
From Federer Require Import Hom NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentSupportLinearUnion IntegralCurrentClassesUP FlatChainsModNuCongruence
  FlatChainsModNuRepresentative FlatChainsModNuNormalMass FlatChainsModNuSplit
  FlatChainsModNuSplitAlgebra
  FlatChainsModNuSliceLimit NuDeformationMassZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuStraighteningSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation sn p := (@nu_support R h2 n Full hFull nu p).

(** Source for [nu_straightening_support_congruent]: the intersection
    defining modular support in Federer 4.2.26, p. 425, ranges over
    the same representatives for congruent currents. *)
Lemma nu_straightening_support_congruent p (T S : C p) :
  cong p T S -> sn p T = sn p S.
Proof.
move=> hC; apply/seteqP; split=> x hx Y hY hCY.
  exact: hx Y hY (nu_congruent_trans hCY (nu_congruent_sym hC)).
exact: hx Y hY (nu_congruent_trans hCY hC).
Qed.

(** Source for [nu_straightening_support_absence]: a point outside the
    intersection on p. 425 is omitted by one integral flat representative. *)
Local Lemma nu_straightening_support_absence p (T : C p) x :
  ~ sn p T x -> exists Y, gif p Y /\ cong p Y T /\ ~ spt p Y x.
Proof.
move=> hx; apply: contrapT=> hNone; apply: hx=> Y hY hC.
apply: contrapT=> hS; apply: hNone.
by exists Y.
Qed.

(** Source for [nu_straightening_support_add]: the support inclusion
    under summation used on p. 417, for the representatives of p. 425. *)
Lemma nu_straightening_support_add p (T S : C p) :
  sn p (T + S) `<=` sn p T `|` sn p S.
Proof.
move=> x hx; apply: contrapT=> hn.
have [Y [hY [eY hYS]]] := nu_straightening_support_absence
  (T:=T) (x:=x) (fun h => hn (or_introl h)).
have [Z [hZ [eZ hZS]]] := nu_straightening_support_absence
  (T:=S) (x:=x) (fun h => hn (or_intror h)).
have hGif := nu_gif_sub hY (nu_gif_neg hZ).
rewrite opprK in hGif.
have hSum := hx (Y + Z) hGif (nu_deformation_congruent_add eY eZ).
have eSum : Y + Z = (1 : R) *: Y + Z by rewrite scale1r.
rewrite eSum in hSum.
have [hSpt|hSpt] :=
  @current_support_linear_union R h2 n p Full hFull 1 Y Z x hSum.
  exact: hYS hSpt.
exact: hZS hSpt.
Qed.

(** Source for [nu_straightening_support_sub]: the residual current
    in the second part of Federer 4.2.19, p. 417, with modular support
    defined on p. 425. *)
Lemma nu_straightening_support_sub p (T S : C p) :
  sn p (T - S) `<=` sn p T `|` sn p S.
Proof.
move=> x hx; apply: contrapT=> hn.
have [Y [hY [eY hYS]]] := nu_straightening_support_absence
  (T:=T) (x:=x) (fun h => hn (or_introl h)).
have [Z [hZ [eZ hZS]]] := nu_straightening_support_absence
  (T:=S) (x:=x) (fun h => hn (or_intror h)).
have hDiff := hx (Y - Z) (nu_gif_sub hY hZ) (nu_congruent_sub eY eZ).
have eDiff : Y - Z = (-1 : R) *: Z + Y by rewrite scaleN1r addrC.
rewrite eDiff in hDiff.
have [hSpt|hSpt] :=
  @current_support_linear_union R h2 n p Full hFull (-1) Z Y x hDiff.
  exact: hZS hSpt.
exact: hYS hSpt.
Qed.

(** Source for [nu_straightening_support_boundary]: the support of
    the modular boundary stays in the original modular support, by
    the intersection on p. 425 and ordinary boundary support. *)
Lemma nu_straightening_support_boundary j (T : C j.+1) :
  sn j (bd j T) `<=` sn j.+1 T.
Proof.
move=> x hx; apply: contrapT=> hn.
have [Y [hY [eY hYS]]] := nu_straightening_support_absence hn.
apply: hYS; apply: current_boundary_support_subset.
exact: hx (bd j Y) (nu_global_boundary_integral_flat hY)
  (nu_congruent_boundary eY).
Qed.
End NuStraighteningSupport.
