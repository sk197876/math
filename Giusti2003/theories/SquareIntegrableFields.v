(** Giusti (2003), Theorem 10.15, pp. 368–369.
    The finite coordinate space of square-integrable fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ModuleQuotient SubspaceCarrier InnerNorm HilbertSpaceUP
  MeasureUP MeasureIntegralUP SummableRealFunctionUP EllipticFiniteTestIntegrals.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableCompleteness FiniteHilbertProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SquareIntegrableFields.
Variables (R : realType) (X : choiceType) (I : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation W := (@giusti_ltwo_subspace R X mu hm).
Local Notation V := (subspace_space W).
Local Notation valF := (@subspace_val R F W).
Local Notation elt f x := ((valF f : X -> R^o) x).
Local Notation Z := (@giusti_ltwo_null_subspace R X mu hm).
Local Notation Q := (@module_quotient R V Z).
Local Notation P := (@quotient_projection R V Z).
Local Notation hScalar := (@giusti_ltwo_quotient_inner_product R X mu hm).
Local Notation B := (@giusti_product_pairing R Q I (@giusti_ltwo_quotient_pairing R X mu hm)).
Local Notation hField := (@giusti_product_inner_product R Q I _ hScalar).

Definition giusti_ltwo_field_projection (f : {ffun I -> V}) : {ffun I -> Q} :=
  [ffun i => P (f i)].

Theorem giusti_ltwo_field_hilbert : is_hilbert_space hField.
Proof.
apply: (@giusti_product_hilbert R Q I _ hScalar).
exact: (@giusti_ltwo_quotient_hilbert R X mu hm).
Qed.

Theorem giusti_ltwo_field_pairing_integral (f g : {ffun I -> V}) :
  is_measure_integral mu (real_total_integrand (fun x : X => \sum_(i : I) elt (f i) x * elt (g i) x))
    (B (giusti_ltwo_field_projection f) (giusti_ltwo_field_projection g))%:E.
Proof.
rewrite /giusti_product_pairing.
under eq_bigr do rewrite /giusti_ltwo_field_projection !ffunE giusti_ltwo_quotient_pairingE.
apply: (@elliptic_finite_test_integrals_sum R X mu hm I
  (fun i x => elt (f i) x * elt (g i) x)).
by move=> i; exact: (@giusti_ltwo_pairing_integral R X mu hm (f i) (g i)).1.
Qed.

Corollary giusti_ltwo_field_norm_integral (f : {ffun I -> V}) :
  is_measure_integral mu (real_total_integrand (fun x : X => \sum_(i : I) (elt (f i) x)^+2))
    ((inner_norm hField (giusti_ltwo_field_projection f))^+2)%:E.
Proof.
have he : (fun x : X => \sum_(i : I) (elt (f i) x)^+2) =
    (fun x : X => \sum_(i : I) elt (f i) x * elt (f i) x).
  by apply: funext=> x; apply: eq_bigr=> i _; rewrite expr2.
by rewrite he inner_norm_sqr; exact: giusti_ltwo_field_pairing_integral.
Qed.
End SquareIntegrableFields.
