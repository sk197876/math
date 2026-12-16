(** Menne (2010), proof of Lemma 3.6, p. 382. On each
    translated component, an open union at radius at most one
    pulls back to the corresponding original subunion. Add the
    disjoint masses to preserve the two comparison bounds. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureFiniteAdditivity RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries.
From Menne2010 Require Import MultilayerBallComponents MultilayerRelocatedComponents MultilayerTranslatedSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RelocatedMass.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Variable F : {fset X}.
Local Notation J := [the finType of (F : Type)].
Local Notation count := (#|J|).
Local Notation index := (@enum_val J predT).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation C := (@menne_component_ball_union R X F).
Variables (a : F -> X) (shift : F -> E) (V : set GB -> \bar R).
Local Notation b := (fun i : F => (a i+shift (root i) : X)).
Local Notation O i := (C a (index i) 1).
Local Notation moved := (@menne_translated_sum R n k count (fun i => O i) (fun i => shift (index i)) V).
Local Notation U c u := (\bigcup_(i : F) B (c i) u).

Lemma menne_3_6_relocated_component_cover (u : R) :
  (\bigcup_(i : 'I_count) C a (index i) u) = U a u.
Proof.
rewrite -menne_component_ball_union_cover; apply/seteqP; split=> x.
- by move=> [i _ close]; exists (index i).
- move=> [l _ close]; exists (enum_rank l)=> //.
  by rewrite enum_rankK.
Qed.

Theorem menne_3_6_relocated_union_mass (u : R) :
  is_varifold V -> u <= 1 ->
  (forall i h : F, root i <> root h -> 2 <= mdist (a i) (a h)) ->
  (forall i h : F, root i <> root h -> 2 <= mdist (b i) (b h)) ->
  varifold_weight moved (U b u) = varifold_weight V (U a u).
Proof.
move=> is_V u1 separate_original separate_moved.
pose mu := varifold_weight V.
have [measure_mu radon_mu] := allard_3_1 is_V.
rewrite menne_3_6_translated_sum_weight.
have -> : (\sum_(i : 'I_count) mu
    ((fun x : X => ((x+shift (index i))%R : X)) @^-1` U b u `&` O i))%E =
    (\sum_(i : 'I_count) mu (C a (index i) u))%E.
  apply: eq_bigr=> i _; congr mu.
  apply: (@menne_3_6_translated_union_preimage_balls R n F a shift (index i) u u1).
  exact: (@menne_component_ball_union_disjoint R X F b 1 (lexx 1) separate_moved (index i)).
pose I : {fset 'I_count} := seq_fset tt (enum 'I_count).
have enumeration : perm_eq I (enum 'I_count).
  apply: uniq_perm; first exact: fset_uniq.
  - exact: enum_uniq.
  - by move=> i; exact: seq_fsetE.
have cover : (\bigcup_(i in [set` I]) C a (index i) u) = (\bigcup_(i : 'I_count) C a (index i) u).
  apply/seteqP; split=> x; first by move=> [i _ near]; exists i.
  move=> [i _ near]; exists i=> //.
  by change (is_true (i \in I)); rewrite /I seq_fsetE mem_enum inE.
have measured i : i \in I -> measure_measurable mu (C a (index i) u).
  move=> _.
  exact: (@radon_open_measurable R X mu radon_mu _ (@menne_component_ball_union_open R X F a (index i) u)).
have disjoint i h : i \in I -> h \in I -> i != h -> forall x, C a (index i) u x -> C a (index h) u x -> False.
  move=> _ _ /eqP different x near_i near_h.
  have different_indices : index i <> index h by move/enum_val_inj.
  have no_overlap := @menne_component_ball_union_disjoint R X F a u u1 separate_original (index i) (index h)
    different_indices.
  have overlap : (C a (index i) u `&` C a (index h) u) x by split.
  by move: overlap; rewrite no_overlap.
have sum := @measure_finite_disjoint_additivity R X _ mu measure_mu (fun i => C a (index i) u) I measured disjoint.
by rewrite cover menne_3_6_relocated_component_cover (perm_big _ enumeration) big_enum in sum.
Qed.

Lemma menne_3_6_relocated_total_mass : moved setT = varifold_weight moved (U b 1).
Proof.
change (varifold_weight moved setT = varifold_weight moved (U b 1)).
rewrite !menne_3_6_translated_sum_weight; apply: eq_bigr=> i _.
rewrite preimage_setT setTI; congr (varifold_weight V _); symmetry.
apply: setIidr=> x [j /eqP same close].
exists j=> //.
have distance (p q : X) : mdist (p+shift (index i) : X) (q+shift (index i) : X) = mdist p q.
  by rewrite !inner_metric_distanceE opprD addrACA addrN addr0.
by rewrite /preimage /metric_open_ball /mkset /= same distance.
Qed.

End RelocatedMass.
