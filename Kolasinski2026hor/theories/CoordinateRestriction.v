(** MK2, Lemma 6.27, pp. 25–27. Coordinate partials agree
    when restricted to a smaller open ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormDifferentialUP
  NormDifferentialLocal NormRegularity NormRegularityOperations RegularityStatement
  RegularityJetPartials RegularityOmegaClasses RegularityLinearStep RegularityLinearCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateRestriction.
Variables (R : realType) (m : nat) (Y : lmodType R) (Q : Y -> Y -> R).
Hypothesis hY : is_inner_product Q.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation D := (regularity_partial hY).
Variables U V : set X.
Hypotheses (hVU : V `<=` U)
  (hV : forall z, V z -> norm_domain_interior (inner_norm hX) V z).
Variable f : X -> Y.

Lemma mk2_coordinate_partial_restrict s x :
  norm_class GX GY U f (size s) -> V x -> D V f s x = D U f s x.
Proof.
elim: s x=> [|i s ih] x hf hx.
  have eU : D U f [::] x = f x by apply: regularity_partial_value; split; [exact: hVU hx | reflexivity].
  have eV : D V f [::] x = f x by apply: regularity_partial_value; split.
  by rewrite eU eV.
have hfV := norm_class_open_restriction hVU hV hf.
have hFU : norm_class GX GY U (D U f s) 1.
  by apply: regularity_partial_seq_class; rewrite addn1.
have hFV := norm_class_open_restriction hVU hV hFU.
have [L [hL _]] := regularity_partial_first_class (leqnn 1) hFU (hVU hx).
have hL' := norm_differential_restrict hVU (@hV x hx) hL.
have hAgree z : V z -> D U f s z = D V f s z.
  by move=> hz; symmetry; exact: (ih z (norm_class_lower (leqnSn _) hf) hz).
rewrite (regularity_partial_cons i hfV hx) (regularity_partial_cons i hf (hVU hx)).
rewrite -(regularity_partial_agree i hAgree hFV hx).
by rewrite (regularity_partial_first i hL) (regularity_partial_first i hL').
Qed.
End CoordinateRestriction.
