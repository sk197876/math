(** Menne (2013), Lemma 3.6, p. 725. Use the same norm on the
    actual second differential and on its symmetric form. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormClassOneUP NormDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  ContinuousMultilinearSymmetricNorm NormHigherDifferentialUP NormHigherDifferentialSymmetricForm
  SymmetricForms SymmetricOperatorNorm SymmetricFormWords SymmetricFormListSlots WhitneyFormBridge
  MultilinearSuccessorArguments SegmentAverageCalculus.
From Menne2013 Require Import HessianSlotDifferential.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianSymmetricForms.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).
Variables (G : H -> R^o) (D : forall j, H -> Z j).
Hypothesis hD : forall j x, DN G j x (D j x).
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation A := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).

Theorem menne_3_6_actual_hessian_forms :
  exists Hess : H -> A,
    (forall z t, Hess z t=ev 2%N [ffun j => tnth t j] (D 2%N z)) /\
    (forall z, op (Hess z)=(ZN 2%N (D 2%N z))%:E) /\
    (forall x y, op (Hess x-Hess y)%R=(ZN 2%N (D 2%N x-D 2%N y))%:E) /\
    forall w, exists L : H -> Hom H R^o,
      (forall z, has_norm_differential N NS setT (fun q => DG q w) z (L z)) /\
      forall z v, L z v=Hess z [tuple w;v].
Proof.
have h z := @norm_higher_differential_symmetric_form_exists R 2 H R^o N NS hN hNS
  Z ev ZN hZ setT G z (D 2%N z) (hD 2%N z).
have [Hess hH] := choice h.
exists Hess; split; first by move=> z; exact: (hH z).1.
split; first by move=> z; exact: (hH z).2.
split.
- move=> x y; apply: (@continuous_multilinear_symmetric_norm R 2 H R^o (Z 2%N) N NS
    hN hNS (ev 2%N) (ZN 2%N) (hZ 2%N)).
  move=> t.
  by rewrite sform_subE (hH x).1 (hH y).1 linearB.
move=> w.
have [L hL] := choice (fun z => @menne_3_6_hessian_slot_differential R H N hN G D hD w z).
exists L; split; first by move=> z; exact: (hL z).1.
move=> z v; rewrite (hL z).2 (hH z).1 -segment_successor_pair.
congr (ev 2%N (multilinear_successor_arguments _ v) (D 2%N z)).
by apply/ffunP=> i; rewrite !ffunE (ord1 i).
Qed.
End HessianSymmetricForms.
