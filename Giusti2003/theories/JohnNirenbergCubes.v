(** Giusti (2003), Lemma 2.3, pp. 58–60.
    Cubes with positive sides inside the initial cube form the domains
    of the induction. Every selected Calderón–Zygmund cube is one of them. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueHaar EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureIntegralUP SummableRealFunctionUP MeasureAlmostUP MeasureAlmostBasic.
From Giusti2003 Require Import CalderonZygmundCubes CalderonZygmundCubeVolume
  CalderonZygmundCellMeans CalderonZygmundDecomposition.
From Giusti2003 Require Import CalderonZygmundChildCube.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Cubes.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.

Definition giusti_jn_cube_spec (a : R_n R n * R) :=
  0 < a.2 /\ giusti_calderon_zygmund_domain a.1 a.2 `<=` root.
Definition giusti_jn_cube := {a | giusti_jn_cube_spec a}.
HB.instance Definition _ := gen_eqMixin giusti_jn_cube.
HB.instance Definition _ := gen_choiceMixin giusti_jn_cube.
Definition giusti_jn_cube_domain (s : giusti_jn_cube) :=
  giusti_calderon_zygmund_domain (proj1_sig s).1 (proj1_sig s).2.
Definition giusti_jn_cube_mass (s : giusti_jn_cube) := (proj1_sig s).2^+n.
Local Notation Q := giusti_jn_cube_domain.
Local Notation mass := giusti_jn_cube_mass.

Lemma giusti_jn_cube_within (s : giusti_jn_cube) : Q s `<=` root.
Proof. exact: (proj2_sig s).2. Qed.

Lemma giusti_jn_cube_mass_positive (s : giusti_jn_cube) : 0 < mass s.
Proof. apply: exprn_gt0; exact: (proj2_sig s).1. Qed.

Lemma giusti_jn_cube_measure (s : giusti_jn_cube) :
  measure_measurable Leb (Q s) /\ Leb (Q s) = (mass s)%:E.
Proof.
case: s=> [[corner side] [hSide hSub]].
pose i : I := [ffun _ => 0%N].
have hi j : (i j < 1)%N by rewrite /i ffunE.
rewrite /giusti_jn_cube_domain /giusti_jn_cube_mass /=.
rewrite -(@giusti_2_10_valid_root R n corner side hSide i hi).
have [hMeas hVolume] := @giusti_2_10_cell_volume R n corner side hSide 0 i hi.
split; first exact: hMeas.
by rewrite hVolume /giusti_calderon_zygmund_side expn0 /= divr1.
Qed.

Lemma giusti_jn_dyadic_child_cube (s : giusti_jn_cube) k (i : I) :
  (exists x, giusti_calderon_zygmund_cube (proj1_sig s).1 (proj1_sig s).2 k i x) ->
  exists t : giusti_jn_cube, Q t =
    giusti_calderon_zygmund_cube (proj1_sig s).1 (proj1_sig s).2 k i.
Proof.
move=> [x hx].
have hi := hx.1.
pose c := (proj1_sig s).1.
pose w := (proj1_sig s).2.
pose a := giusti_2_10_child_corner c w k i.
pose b := giusti_calderon_zygmund_side w k.
have hEq : giusti_calderon_zygmund_cube c w k i = giusti_calderon_zygmund_domain a b :=
  @giusti_2_10_child_cube_domain R n c w k i hi.
have hSpec : giusti_jn_cube_spec (a,b).
  split; first exact: (@giusti_calderon_zygmund_side_positive R w (proj2_sig s).1 k).
  change (giusti_calderon_zygmund_domain a b `<=` root).
  rewrite -hEq=> z hz.
  apply: (@giusti_jn_cube_within s z).
  exact: (@giusti_calderon_zygmund_cube_within R n c w (proj2_sig s).1 k i z hz).
exists (exist _ (a,b) hSpec); exact: esym hEq.
Qed.

Theorem giusti_2_3_calderon_zygmund_children (s : giusti_jn_cube) (g : E -> R) (level : R) :
  0 < level -> is_measure_summable Leb (real_total_integrand g) -> (forall x, 0 <= g x) ->
  giusti_calderon_zygmund_mean Leb g (Q s) <= level ->
  exists (D : set (nat*I)) (child : nat*I -> giusti_jn_cube),
    countable D /\ (forall i, D i -> Q (child i) `<=` Q s) /\
    (forall i, D i -> level < giusti_calderon_zygmund_mean Leb g (Q (child i)) <= (2:R)^+n*level) /\
    (forall i j x, D i -> D j -> Q (child i) x -> Q (child j) x -> i = j) /\
    measure_almost_everywhere Leb [set x | Q s x ->
      ~ (\bigcup_(i in D) Q (child i)) x -> g x <= level].
Proof.
move=> hLevel hg hPos hBound.
pose c := (proj1_sig s).1.
pose w := (proj1_sig s).2.
have hW : 0 < w := (proj2_sig s).1.
pose C i := giusti_calderon_zygmund_cube c w i.1 i.2.
have [D [hCount [hD [hDisj hCover]]]] :=
  @giusti_2_10_calderon_zygmund R n c w hW g hg hPos level hBound.
have hChild i : D i -> exists t : giusti_jn_cube, Q t = C i.
  move=> hi.
  have [hMeas [hSub /andP [hStrict _]]] := hD i hi.
  have hValid j : (i.2 j < 2^i.1)%N.
    apply/negP=> hInvalid.
    have he : C i = set0.
      apply: giusti_2_10_invalid_cell_empty=> hAll.
      by move: hInvalid; rewrite hAll.
    change (is_true (level < giusti_calderon_zygmund_mean Leb g (C i))) in hStrict.
    by move: hStrict; rewrite he (@giusti_2_10_empty_mean R n g) ltNge (ltW hLevel).
  pose a := giusti_2_10_child_corner c w i.1 i.2.
  pose b := giusti_calderon_zygmund_side w i.1.
  have hEq : C i = giusti_calderon_zygmund_domain a b :=
    @giusti_2_10_child_cube_domain R n c w i.1 i.2 hValid.
  have hSpec : giusti_jn_cube_spec (a,b).
    split; first exact: giusti_calderon_zygmund_side_positive.
    rewrite /= -hEq=> x hx.
    exact: (@giusti_jn_cube_within s x (@hSub x hx)).
  exists (exist _ (a,b) hSpec); exact: esym hEq.
have hAll i : exists t : giusti_jn_cube, D i -> Q t = C i.
  case: (pselect (D i))=> hi; last by exists s.
  by have [t he] := hChild i hi; exists t.
have [child hEq] := choice hAll.
exists D, child; split=> //; split.
- move=> i hi; rewrite (hEq i hi); exact: (hD i hi).2.1.
split.
- move=> i hi; rewrite (hEq i hi); exact: (hD i hi).2.2.
split.
- move=> i j x hi hj; rewrite (hEq i hi) (hEq j hj).
  exact: (@hDisj i j x hi hj).
apply: (measure_almost_everywhere_mono hLeb _ hCover)=> x hx hX hxNot.
have hNotC : ~ (\bigcup_(i in D) C i) x.
  move=> [i hi hCi].
  apply: hxNot; exists i=> //.
  by rewrite (hEq i hi).
exact: hx hX hNotC.
Qed.
End Cubes.
