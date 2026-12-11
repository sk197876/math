(** Federer (1969), 4.2.25(g), p. 423. Indecomposability is preserved
    when reversing orientation. A nonzero integral part exhausts an
    indecomposable current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces NormalCurrentsUP
  IntegralCurrentClassesUP IndecomposableCurrentStatement
  IndecomposableCurrentNormalMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IndecomposableTopSign.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C := (@current_space R h2 n setT hFull m).
Local Notation normmass := (@current_normal_mass R h2 n setT hFull m).
Local Notation intg := (@is_integral_current R h2 n setT hFull m).
Local Notation indecomp := (@is_indecomposable_current R h2 n m).

(** Source for [indecomposable_current_opposite]: reversing the
    orientation preserves indecomposability by the definition at
    the beginning of 4.2.25, p. 420. The signed form at p. 423 uses
    this symmetry. *)
Lemma indecomposable_current_opposite (T : C) : indecomp T -> indecomp (- T).
Proof.
move=> [hInt hNo]; split; first exact: indecomposable_integral_negate hInt.
move=> [Q [hQ hQ0 hR eN]].
have e : - (T - - Q) = - T - Q.
  change (- (T + - - Q) = - T + - Q).
  by rewrite opprK opprD.
apply: hNo; exists (- Q); split.
- exact: indecomposable_integral_negate hQ.
- move=> hz; apply: hQ0; by rewrite -[Q]opprK hz oppr0.
- move=> hz; apply: hR; by rewrite -e hz oppr0.
rewrite -(indecomposable_normal_mass_negate T) eN -e.
by rewrite !indecomposable_normal_mass_negate.
Qed.

(** Source for [indecomposable_nonzero_part_eq]: if Q is a nonzero
    integral part and the normal masses add as in 4.2.25, p. 420,
    indecomposability gives T=Q. Used for the characteristic layer
    of 4.2.25(g), p. 423. *)
Lemma indecomposable_nonzero_part_eq (T Q : C) : indecomp T -> intg Q ->
  Q <> 0 -> normmass T = (normmass Q + normmass (T - Q))%E -> T = Q.
Proof.
move=> [_ hNo] hQ hQ0 eN.
apply: contrapT => hNe; apply: hNo.
exists Q; split=> // hz.
apply: hNe; by rewrite -(subrK Q T) hz add0r.
Qed.

Local Notation H := (forall x : X, setT x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) setT x).
Local Notation CAt hU := (@current_space R h2 n setT hU m).
Local Notation iAt hU := (@is_integral_current R h2 n setT hU m).
Local Notation NAt hU := (@current_normal_mass R h2 n setT hU m).
(** Source for [indecomposable_full_domain]: the original predicate
    of 4.2.25, p. 420, with an explicit proof of the whole-space
    interior property. This permits the use of the interior witness
    in the definition of the canonical coarea currents of 4.5.9. *)
Definition indecomposable_full_domain (hU : H) (T : CAt hU) : Prop :=
  iAt hU T /\
  ~ exists Q : CAt hU, [ /\ iAt hU Q, Q <> 0, T - Q <> 0 &
    NAt hU T = (NAt hU Q + NAt hU (T - Q))%E].

Local Notation iParts hU T := (@indecomposable_full_domain hU T).

(** Source for [indecomposable_full_domain_opposite]: the same
    orientation symmetry in 4.2.25(g), p. 423, with either proof
    of the whole-space interior hypothesis used in 4.5.9. *)
Lemma indecomposable_full_domain_opposite (hU : H) (T : CAt hU) :
  iParts hU T -> iParts hU (- T).
Proof.
move: T; rewrite (Prop_irrelevance hU hFull).
exact: indecomposable_current_opposite.
Qed.

(** Source for [indecomposable_full_domain_part_eq]: the original
    condition of 4.2.25(g), p. 423, is invariant under the choice
    of interior witness for the whole Euclidean space. *)
Lemma indecomposable_full_domain_part_eq (hU : H) (T Q : CAt hU) :
  iParts hU T -> iAt hU Q -> Q <> 0 ->
  NAt hU T = (NAt hU Q + NAt hU (T - Q))%E -> T = Q.
Proof.
move: T Q; rewrite (Prop_irrelevance hU hFull).
exact: indecomposable_nonzero_part_eq.
Qed.

End IndecomposableTopSign.
