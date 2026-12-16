(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    Take the coordinate partials in the base directions of the
    product while leaving the averaging parameter fixed. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ScalarInnerProduct
  FiniteCoordinates InnerNorm HilbertFormCompactness RealNormUP ProductInner ProductInnerPairRegularity
  NormDifferentialUP NormDifferentialSealed NormRegularity NormRegularityOperations
  PartialFunctionExtensionSealed Hom.
From MK2 Require Import ReachDerivativeFields.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetJointPartials.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation SP := (scalar_inner_productP R).
Local Notation P := [the lmodType R of (X * R^o)%type].
Local Notation PP := (product_inner_productP IP SP).
Local Notation NP := (inner_norm PP).
Local Notation GP := (inner_norm_real_norm PP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation J := (@product_first_injection_hom R X R^o).
Local Notation e := (@coordinate_basis R m).
Variables (V : set P) (p : P -> R^o).

Local Definition derivative (u : P -> R^o) : P -> Hom P R^o :=
  @PartialFunctionExtension.value P (Hom P R^o) (@NormDifferential.value R P R^o NP NS GP GS V u) 0.

Local Fixpoint word (w : seq 'I_m) : P -> R^o :=
  match w with
  | [::] => p
  | i::s => fun x => derivative (word s) x (J (e i))
  end.

Theorem mk2_10_5_joint_base_partial_fields :
  norm_class_all_orders GP GS V p ->
  exists (q : seq 'I_m -> P -> R^o) (L : seq 'I_m -> P -> Hom P R^o),
    q [::]=p /\
    (forall w, norm_class_all_orders GP GS V (q w)) /\
    (forall w z, V z -> has_norm_differential NP NS V (q w) z (L w z)) /\
    forall w i z, L w z (J (e i)) = q (i::w) z.
Proof.
move=> smooth.
have unique u z D : has_norm_differential NP NS V u z D -> derivative u z=D.
  move=> actual.
  exact: (@PartialFunctionExtension.laws P (Hom P R^o)
    (@NormDifferential.value R P R^o NP NS GP GS V u) 0 z D
    ((@NormDifferential.laws R P R^o NP NS GP GS V u z D).2 actual)).
have class_word w : norm_class_all_orders GP GS V (word w).
  elim: w=> [|i w ih] j; first exact: smooth.
  have [D [actual directional]] := @mk2_class_directional_fields R P R^o NP NS GP GS V (word w) j (ih j.+1).
  apply: norm_class_domain_agreement _ (directional (J (e i)))=> z within.
  by rewrite /= (unique _ _ _ (actual z within)).
exists word, (fun w => derivative (word w)); split; first by [].
split; first exact class_word.
split; last by [].
move=> w z within.
have [D [actual _]] := @mk2_class_directional_fields R P R^o NP NS GP GS V (word w) 0%N (class_word w 1%N).
change (has_norm_differential NP NS V (word w) z (derivative (word w) z)).
rewrite (unique _ _ _ (actual z within)).
exact (actual z within).
Qed.

End DecayJetJointPartials.
